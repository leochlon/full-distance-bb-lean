import LeanBB.LiftChecker
set_option maxHeartbeats 0
namespace LeanBB

structure LiftCutData where
  classes : List Nat
  w : Nat
  value : Nat

def validLiftCut (source : Nat → Effect) (choices : Nat → List Nat) (d : LiftCutData) : Bool :=
  let expected : Nat := ((d.classes : Multiset Nat).map (liftPhase source choices d.w)).sum
  d.classes.all (fun c => (choices c).all (fun i =>
    let a : Nat := liftParity d.w (source i).1
    let b : Nat := liftPhase source choices d.w c
    a == b)) && expected == d.value

def checkFastLift (source : Nat → Effect) (choices : Nat → List Nat)
    (cuts : Nat → LiftCutData) (count : Nat)
    (cert : LiftCertificate) (classes : List Nat) (sig : Nat) : Bool :=
  match cert with
  | .cut k =>
    let actual : Nat := liftParity (cuts k).w sig
    k < count && classes == (cuts k).classes && actual != (cuts k).value
  | .branch children =>
    match classes with
    | [] => false
    | c :: cs => (choices c).all (fun i =>
      checkFastLift source choices cuts count (children i) cs (Nat.xor sig (source i).1))
termination_by structural classes

theorem validated_lift_cut (source : Nat → Effect) (choices : Nat → List Nat)
    (d : LiftCutData) (sig : Nat)
    (hv : validLiftCut source choices d = true)
    (bad : (liftParity d.w sig : Nat) ≠ d.value) :
    checkLiftCut source choices d.classes sig d.w = true := by
  simp only [validLiftCut,Bool.and_eq_true,beq_iff_eq] at hv
  simp only [checkLiftCut,Bool.and_eq_true,bne_iff_ne]
  exact ⟨hv.1,by simpa only [hv.2] using bad⟩

theorem fastLiftCut_sound (source : Nat → Effect) (cls : Nat → Nat)
    (choices : Nat → List Nat) (cuts : Nat → LiftCutData) (count : Nat)
    (hvalid : ∀ k, k < count → validLiftCut source choices (cuts k) = true)
    (classes : List Nat) (sig k : Nat) (s : Multiset Nat)
    (checked : (let actual : Nat := liftParity (cuts k).w sig
      k < count && classes == (cuts k).classes && actual != (cuts k).value) = true)
    (hclasses : s.map cls = (classes : Multiset Nat))
    (hchoices : ∀ i ∈ s, i ∈ choices (cls i)) :
    (effect source s).1 ≠ (sig : XorNat) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at checked
  have hh := validated_lift_cut source choices (cuts k) sig (hvalid k checked.1.1) checked.2
  rw [← checked.1.2] at hh
  exact checkLiftCut_sound source cls choices classes sig (cuts k).w s hh hclasses hchoices

theorem checkFastLift_sound (source : Nat → Effect) (cls : Nat → Nat)
    (choices : Nat → List Nat) (cuts : Nat → LiftCutData) (count : Nat)
    (hvalid : ∀ k, k < count → validLiftCut source choices (cuts k) = true)
    (cert : LiftCertificate)
    (classes : List Nat) (sig : Nat) (s : Multiset Nat)
    (checked : checkFastLift source choices cuts count cert classes sig = true)
    (hclasses : s.map cls = (classes : Multiset Nat))
    (hchoices : ∀ i ∈ s, i ∈ choices (cls i)) :
    (effect source s).1 ≠ (sig : XorNat) := by
  induction classes generalizing cert sig s with
  | nil =>
    cases cert with
    | cut w => exact fastLiftCut_sound source cls choices cuts count hvalid [] sig w s (by simpa only [checkFastLift] using checked) hclasses hchoices
    | branch children => simp [checkFastLift] at checked
  | cons c cs ih =>
    cases cert with
    | cut w => exact fastLiftCut_sound source cls choices cuts count hvalid (c::cs) sig w s (by simpa only [checkFastLift] using checked) hclasses hchoices
    | branch children =>
      have hc : c ∈ s.map cls := by rw [hclasses]; simp
      obtain ⟨i, hi, hci⟩ := Multiset.mem_map.mp hc
      have hic := hchoices i hi
      rw [hci] at hic
      have hcheck := checked
      simp only [checkFastLift,List.all_eq_true] at hcheck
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


#print axioms checkFastLift_sound
end LeanBB
