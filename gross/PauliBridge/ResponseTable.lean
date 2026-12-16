import PauliBridge.DualCore

namespace PauliBridge.Dual

/-- A complete binary lookup tree. Updates and lookups inspect only one path.
    The depth bound prevents the aliasing possible with unrestricted indices. -/
inductive Table (α : Type) : Nat → Type where
  | leaf (value : α) : Table α 0
  | node {d : Nat} (even odd : Table α d) : Table α (d + 1)

def Table.get : Table α d → Nat → α
  | .leaf a, _ => a
  | .node e o, i => if i % 2 = 0 then e.get (i / 2) else o.get (i / 2)

def Table.put : Table α d → Nat → α → Table α d
  | .leaf _, _, a => .leaf a
  | .node e o, i, a =>
      if i % 2 = 0 then .node (e.put (i / 2) a) o
      else .node e (o.put (i / 2) a)

def Table.fill (d : Nat) (a : α) : Table α d :=
  match d with
  | 0 => .leaf a
  | d + 1 => .node (fill d a) (fill d a)

@[simp] theorem Table.get_fill (d : Nat) (a : α) (i : Nat) :
    (fill d a).get i = a := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [fill, get, ih]

theorem Table.get_put (t : Table α d) (i j : Nat) (a : α)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (t.put i a).get j = if j = i then a else t.get j := by
  induction t generalizing i j with
  | leaf v =>
      have hi0 : i = 0 := by simpa using hi
      have hj0 : j = 0 := by simpa using hj
      subst i; subst j; rfl
  | @node d e o ihe iho =>
      have hi' : i / 2 < 2 ^ d := by rw [Nat.pow_succ] at hi; omega
      have hj' : j / 2 < 2 ^ d := by rw [Nat.pow_succ] at hj; omega
      have him : i % 2 < 2 := Nat.mod_lt _ (by decide)
      have hjm : j % 2 < 2 := Nat.mod_lt _ (by decide)
      by_cases hpi : i % 2 = 0 <;> by_cases hpj : j % 2 = 0
      · have eq : (j / 2 = i / 2) ↔ j = i := by omega
        simp only [put, hpi, if_true, get, hpj, ihe _ _ hi' hj', eq]
      · have ne : j ≠ i := by omega
        simp [put, get, hpi, hpj, ne]
      · have ne : j ≠ i := by omega
        simp [put, get, hpi, hpj, ne]
      · have eq : (j / 2 = i / 2) ↔ j = i := by omega
        simp only [put, hpi, if_false, get, hpj, iho _ _ hi' hj', eq]

def Table.function (t : Table α d) : Fin (2 ^ d) → α := fun i => t.get i.val

def Table.bump (t : Table LeanBB.Effect d) (i : Fin (2 ^ d)) (a : LeanBB.Effect) :
    Table LeanBB.Effect d := t.put i.val (t.get i.val + a)

theorem Table.function_bump (t : Table LeanBB.Effect d) (i : Fin (2 ^ d))
    (a : LeanBB.Effect) :
    (t.bump i a).function = addAt t.function i a := by
  funext j
  simp only [function, bump, get_put _ _ _ _ i.isLt j.isLt, addAt, single]
  by_cases h : j = i
  · subst j; simp
  · have hv : j.val ≠ i.val := fun hh => h (Fin.ext hh)
    simp [h, hv]

#print axioms Table.get_put
#print axioms Table.function_bump
end PauliBridge.Dual
