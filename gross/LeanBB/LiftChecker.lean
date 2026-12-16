import LeanBB.Morphisms

set_option maxHeartbeats 0
namespace LeanBB

def liftParity (w : Nat) : XorNat →+ XorNat := (parityHom 10).comp (maskHom w)
def liftPhase (source : Nat → Effect) (choices : Nat → List Nat) (w c : Nat) : XorNat :=
  liftParity w (source ((choices c).headD 0)).1

def checkLiftCut (source : Nat → Effect) (choices : Nat → List Nat)
    (classes : List Nat) (sig w : Nat) : Bool :=
  let expected : Nat := ((classes : Multiset Nat).map (liftPhase source choices w)).sum
  classes.all (fun c => (choices c).all (fun i =>
    let a : Nat := liftParity w (source i).1
    let b : Nat := liftPhase source choices w c
    a == b)) &&
    (let actual : Nat := liftParity w sig; actual != expected)

inductive LiftCertificate where
  | cut (w : Nat)
  | branch (children : Nat → LiftCertificate)

def checkLift (source : Nat → Effect) (choices : Nat → List Nat)
    (cert : LiftCertificate) (classes : List Nat) (sig : Nat) : Bool :=
  match cert with
  | .cut w => checkLiftCut source choices classes sig w
  | .branch children =>
    match classes with
    | [] => false
    | c :: cs => (choices c).all (fun i =>
      checkLift source choices (children i) cs (Nat.xor sig (source i).1))
termination_by structural classes

theorem phase_effect (source : Nat → Effect) (cls : Nat → Nat)
    (f : XorNat →+ XorNat) (phase : Nat → XorNat) (s : Multiset Nat)
    (hlocal : ∀ i ∈ s, f (source i).1 = phase (cls i)) :
    f (effect source s).1 = ((s.map cls).map phase).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons i s ih =>
    have hi := hlocal i (by simp)
    have hs := ih (fun j hj => hlocal j (by simp [hj]))
    simp only [effect_cons,Prod.fst_add,map_add,Multiset.map_cons,Multiset.sum_cons]
    rw [hi,hs]

theorem checkLiftCut_sound (source : Nat → Effect) (cls : Nat → Nat)
    (choices : Nat → List Nat) (classes : List Nat) (sig w : Nat)
    (s : Multiset Nat)
    (checked : checkLiftCut source choices classes sig w = true)
    (hclasses : s.map cls = (classes : Multiset Nat))
    (hchoices : ∀ i ∈ s, i ∈ choices (cls i)) :
    (effect source s).1 ≠ (sig : XorNat) := by
  simp only [checkLiftCut,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,bne_iff_ne] at checked
  have hlocal : ∀ i ∈ s, liftParity w (source i).1 = liftPhase source choices w (cls i) := by
    intro i hi
    have hc : cls i ∈ classes := by
      have hmem : cls i ∈ s.map cls := Multiset.mem_map.mpr ⟨i,hi,rfl⟩
      rw [hclasses] at hmem
      exact hmem
    exact checked.1 (cls i) hc i (hchoices i hi)
  have hs := phase_effect source cls (liftParity w) (liftPhase source choices w) s hlocal
  rw [hclasses] at hs
  intro he
  rw [he] at hs
  exact checked.2 hs

theorem checkLift_sound (source : Nat → Effect) (cls : Nat → Nat)
    (choices : Nat → List Nat) (cert : LiftCertificate)
    (classes : List Nat) (sig : Nat) (s : Multiset Nat)
    (checked : checkLift source choices cert classes sig = true)
    (hclasses : s.map cls = (classes : Multiset Nat))
    (hchoices : ∀ i ∈ s, i ∈ choices (cls i)) :
    (effect source s).1 ≠ (sig : XorNat) := by
  induction classes generalizing cert sig s with
  | nil =>
    cases cert with
    | cut w => exact checkLiftCut_sound source cls choices [] sig w s (by simpa only [checkLift] using checked) hclasses hchoices
    | branch children => simp [checkLift] at checked
  | cons c cs ih =>
    cases cert with
    | cut w => exact checkLiftCut_sound source cls choices (c::cs) sig w s (by simpa only [checkLift] using checked) hclasses hchoices
    | branch children =>
      have hc : c ∈ s.map cls := by rw [hclasses]; simp
      obtain ⟨i, hi, hci⟩ := Multiset.mem_map.mp hc
      have hic := hchoices i hi
      rw [hci] at hic
      have hcheck := checked
      simp only [checkLift,List.all_eq_true] at hcheck
      have hsub := hcheck i hic
      obtain ⟨s', hs⟩ := Multiset.exists_cons_of_mem hi
      have hmap : s'.map cls = (cs : Multiset Nat) := by
        have he : (c ::ₘ 0) + s'.map cls = (c ::ₘ 0) + (cs : Multiset Nat) := by
          simpa only [hs,Multiset.map_cons,hci,← Multiset.cons_coe,
            Multiset.cons_add,zero_add] using hclasses
        exact add_left_cancel he
      have hch : ∀ j ∈ s', j ∈ choices (cls j) := by
        intro j hj
        exact hchoices j (by rw [hs]; exact Multiset.mem_cons_of_mem hj)
      have hno := ih (children i) (Nat.xor sig (source i).1) s' hsub hmap hch
      intro hzero
      have he : Nat.xor (source i).1 (effect source s').1 = sig := by
        simpa only [hs,effect_cons,Prod.fst_add] using hzero
      apply hno
      rw [← he]
      change (effect source s').1 =
        Nat.xor (Nat.xor (source i).1 (effect source s').1) (source i).1
      have cancel (a b : Nat) : Nat.xor (Nat.xor a b) a = b := by
        calc
          Nat.xor (Nat.xor a b) a = Nat.xor (Nat.xor b a) a :=
            congrArg (fun v : Nat => Nat.xor v a) (Nat.xor_comm a b)
          _ = Nat.xor b (Nat.xor a a) := Nat.xor_assoc b a a
          _ = b := by
            rw [show Nat.xor a a = 0 from Nat.xor_self a]
            exact Nat.xor_zero b
      exact (cancel (source i).1 (effect source s').1).symm

#print axioms checkLift_sound
end LeanBB
