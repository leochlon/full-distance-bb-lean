import PauliBridge.Concrete

/-! A source-level subset of Stim, sufficient for the two frozen circuits.
The source AST retains reset bases, grouped target order, decimal probability
digits, detector coordinates and relative record offsets. There is no REPEAT
constructor: the frozen input files contain no repetition syntax.

The atomic AST is intentionally separate from the packed-frame IR: resetZ and
resetX have different quantum meanings, even though both erase a relative frame.
-/
namespace PauliBridge.Source

inductive Op where
  | cx (c t : Nat)
  | resetZ (q : Nat)
  | resetX (q : Nat)
  | mz (q r : Nat)
  | mx (q r : Nat)
  | det (d : Nat) (rs : List Nat)
  | obs (o : Nat) (rs : List Nat)
  | noise (loc kind q t : Nat)
  | tick
  deriving DecidableEq, Repr

def Op.erase : Op → Concrete.Op
  | .cx c t => .cx c t
  | .resetZ q | .resetX q => .reset q
  | .mz q r => .mz q r
  | .mx q r => .mx q r
  | .det d rs => .det d rs
  | .obs o rs => .obs o rs
  | .noise l k q t => .noise l k q t
  | .tick => .tick

structure Decimal where
  whole : Nat
  fraction : List Nat
  deriving DecidableEq, Repr

def Decimal.denominator (p : Decimal) : Nat := 10 ^ p.fraction.length
def Decimal.numerator (p : Decimal) : Nat :=
  p.whole * p.denominator + p.fraction.foldl (fun n d => 10 * n + d) 0
def Decimal.validProbability (p : Decimal) : Bool :=
  p.fraction.all (· < 10) && 0 < p.numerator && p.numerator < p.denominator
def Decimal.render (p : Decimal) : String :=
  toString p.whole ++ "." ++ String.join (p.fraction.map toString)

inductive Command where
  | resetZ (qs : List Nat)
  | resetX (qs : List Nat)
  | measureZ (qs : List Nat)
  | measureX (qs : List Nat)
  | cx (pairs : List (Nat × Nat))
  | xError (p : Decimal) (qs : List Nat)
  | zError (p : Decimal) (qs : List Nat)
  | depolarize1 (p : Decimal) (qs : List Nat)
  | depolarize2 (p : Decimal) (pairs : List (Nat × Nat))
  | detector (coordinates : List Nat) (backrefs : List Nat)
  | observable (index : Nat) (backrefs : List Nat)
  | tick
  deriving DecidableEq, Repr

def joinNats (xs : List Nat) : String := String.intercalate " " (xs.map toString)
def suffixTargets (xs : List Nat) : String :=
  if xs.isEmpty then "" else " " ++ joinNats xs
def pairTargets (ps : List (Nat × Nat)) : List Nat :=
  ps.flatMap fun p => [p.1, p.2]
def renderBackrefs (rs : List Nat) : String :=
  String.join (rs.map fun r => " rec[-" ++ toString r ++ "]")
def Command.render : Command → String
  | .resetZ qs => "R" ++ suffixTargets qs
  | .resetX qs => "RX" ++ suffixTargets qs
  | .measureZ qs => "M" ++ suffixTargets qs
  | .measureX qs => "MX" ++ suffixTargets qs
  | .cx ps => "CX" ++ suffixTargets (pairTargets ps)
  | .xError p qs => "X_ERROR(" ++ p.render ++ ")" ++ suffixTargets qs
  | .zError p qs => "Z_ERROR(" ++ p.render ++ ")" ++ suffixTargets qs
  | .depolarize1 p qs => "DEPOLARIZE1(" ++ p.render ++ ")" ++ suffixTargets qs
  | .depolarize2 p ps => "DEPOLARIZE2(" ++ p.render ++ ")" ++ suffixTargets (pairTargets ps)
  | .detector cs rs =>
      "DETECTOR(" ++ String.intercalate ", " (cs.map toString) ++ ")" ++ renderBackrefs rs
  | .observable n rs => "OBSERVABLE_INCLUDE(" ++ toString n ++ ")" ++ renderBackrefs rs
  | .tick => "TICK"

def renderProgram (cs : List Command) : String :=
  String.join (cs.map fun c => c.render ++ "\n")

structure Counters where
  measurements : Nat := 0
  detectors : Nat := 0
  locations : Nat := 0
  deriving DecidableEq, Repr

def references (s : Counters) (rs : List Nat) : Option (List Nat) :=
  if rs.all (fun r => 0 < r && r ≤ s.measurements) then
    some (rs.map fun r => s.measurements - r)
  else none

def indexed (n : Nat) (xs : List α) (f : Nat → α → β) : List β :=
  (xs.zipIdx n).map fun (a, i) => f i a

def noise1 (s : Counters) (kind : Nat) (p : Decimal) (qs : List Nat) :
    Option (Counters × List Op) :=
  if p.validProbability then
    some ({ s with locations := s.locations + qs.length },
      indexed s.locations qs fun i q => .noise i kind q q)
  else none

def Command.lower (s : Counters) : Command → Option (Counters × List Op)
  | .resetZ qs => some (s, qs.map Op.resetZ)
  | .resetX qs => some (s, qs.map Op.resetX)
  | .measureZ qs => some ({ s with measurements := s.measurements + qs.length },
      indexed s.measurements qs fun r q => .mz q r)
  | .measureX qs => some ({ s with measurements := s.measurements + qs.length },
      indexed s.measurements qs fun r q => .mx q r)
  | .cx ps =>
      if ps.all (fun p => p.1 != p.2) then
        some (s, ps.map fun (c, t) => .cx c t)
      else none
  | .xError p qs => noise1 s 0 p qs
  | .zError p qs => noise1 s 1 p qs
  | .depolarize1 p qs => noise1 s 2 p qs
  | .depolarize2 p ps =>
      if p.validProbability && ps.all (fun p => p.1 != p.2) then
        some ({ s with locations := s.locations + ps.length },
          indexed s.locations ps fun i (q, t) => .noise i 3 q t)
      else none
  | .detector _ rs => do
      let refs ← references s rs
      pure ({ s with detectors := s.detectors + 1 }, [.det s.detectors refs])
  | .observable n rs => do
      let refs ← references s rs
      pure (s, [.obs n refs])
  | .tick => some (s, [.tick])

def lowerProgram : List Command → Counters → Option (Counters × List Op)
  | [], s => some (s, [])
  | c :: cs, s => do
      let (s', ops) ← c.lower s
      let (s'', rest) ← lowerProgram cs s'
      pure (s'', ops ++ rest)

theorem lowerProgram_append (a b : List Command) (s t u : Counters)
    (xs ys : List Op) (ha : lowerProgram a s = some (t, xs))
    (hb : lowerProgram b t = some (u, ys)) :
    lowerProgram (a ++ b) s = some (u, xs ++ ys) := by
  induction a generalizing s xs with
  | nil =>
      simp only [lowerProgram, Option.some.injEq, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      simpa using hb
  | cons c a ih =>
      cases h : c.lower s with
      | none => simp [lowerProgram, h] at ha
      | some v =>
          rcases v with ⟨s', zs⟩
          cases ht : lowerProgram a s' with
          | none => simp [lowerProgram, h, ht] at ha
          | some v =>
              rcases v with ⟨t', ws⟩
              have he : t' = t ∧ zs ++ ws = xs := by
                simpa [lowerProgram, h, ht] using ha
              rcases he with ⟨rfl, rfl⟩
              simpa [lowerProgram, h, List.append_assoc] using
                congrArg (fun v : Option (Counters × List Op) => do
                  let (u, ts) ← v
                  pure (u, zs ++ ts)) (ih s' ws ht)

theorem erase_append (xs ys : List Op) :
    (xs ++ ys).map Op.erase = xs.map Op.erase ++ ys.map Op.erase := by
  exact List.map_append

theorem reset_basis_distinct (q : Nat) : Op.resetZ q ≠ Op.resetX q := by
  intro h
  cases h

theorem reset_erasure_equal (q : Nat) : (Op.resetZ q).erase = (Op.resetX q).erase := rfl

#print axioms lowerProgram_append
#print axioms erase_append
#print axioms reset_basis_distinct
end PauliBridge.Source
