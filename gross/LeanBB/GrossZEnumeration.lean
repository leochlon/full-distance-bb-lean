import LeanBB.GrossZAssembly.A000Root
import LeanBB.GrossZAssembly.A002Root
import LeanBB.GrossZAssembly.A003Root
import LeanBB.GrossZAssembly.A006Root
import LeanBB.GrossZAssembly.A011Root
import LeanBB.GrossZAssembly.A360Root
import LeanBB.GrossZAssembly.A361Root
import LeanBB.GrossZAssembly.A362Root
import LeanBB.GrossZPatternClosure
import LeanBB.EnumerationThreshold
import Mathlib.Tactic.IntervalCases
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 2000
namespace LeanBB.GrossZEnumeration

noncomputable def certificates : Nat → EnumCertificate
  | 0 => GrossZChunks.A000.root
  | 1 => GrossZChunks.A002.root
  | 2 => GrossZChunks.A003.root
  | 3 => GrossZChunks.A006.root
  | 4 => GrossZChunks.A011.root
  | 5 => GrossZChunks.A360.root
  | 6 => GrossZChunks.A361.root
  | _ => GrossZChunks.A362.root

theorem allChecked (r : Nat) (hr : r < 8) :
    checkEnum GrossZFast.model GrossZPatterns.patterns GrossZPatterns.count (certificates r) 10
      (GrossZFast.model.columns (GrossZSymmetry.anchor r))
      (rankAllowed GrossZFast.model GrossZSymmetry.rank r (GrossZSymmetry.anchor r))
      [GrossZSymmetry.anchor r] = true := by
  interval_cases r
  · exact GrossZChunks.A000.checked
  · exact GrossZChunks.A002.checked
  · exact GrossZChunks.A003.checked
  · exact GrossZChunks.A006.checked
  · exact GrossZChunks.A011.checked
  · exact GrossZChunks.A360.checked
  · exact GrossZChunks.A361.checked
  · exact GrossZChunks.A362.checked

theorem minimum_recognized (s : Multiset Nat)
    (hm : MinimumFailure GrossZFast.model.effects GrossZFast.model.n s) (hc : s.card ≤ 11) :
    GrossZPatterns.Recognized s :=
  enumerated_minimum GrossZFast.model GrossZFast.modelSound GrossZSymmetry.generator
    GrossZSymmetry.rank GrossZSymmetry.anchor (fun i => GrossZSymmetry.words.get i) 8
    GrossZSymmetry.rank_bound GrossZSymmetry.generator_rank GrossZSymmetry.selected
    11 GrossZPatterns.patterns GrossZPatterns.count certificates allChecked GrossZPatterns.Recognized
    (fun k hk => ⟨k,hk,rfl⟩) GrossZPatterns.recognized_back s hm hc

theorem lower (s : Multiset Nat) (hv : Valid GrossZFast.model.n s)
    (hf : Failure GrossZFast.model.effects s) : 11 ≤ s.card := by
  by_contra hn
  obtain ⟨t,ht,htc⟩ := exists_minimum_failure hv hf
  have hsmall : t.card ≤ 11 := by omega
  have hsize := GrossZPatterns.recognized_size t (minimum_recognized t ht hsmall)
  omega

theorem recognized_small (s : Multiset Nat) (hv : Valid GrossZFast.model.n s)
    (hf : Failure GrossZFast.model.effects s) (hc : s.card ≤ 11) : GrossZPatterns.Recognized s := by
  have hm : MinimumFailure GrossZFast.model.effects GrossZFast.model.n s := {
    valid := hv
    failure := hf
    minimal := by
      intro t htv hlt htf
      have hh := lower t htv htf
      omega }
  exact minimum_recognized s hm hc

#print axioms lower
#print axioms recognized_small
end LeanBB.GrossZEnumeration
