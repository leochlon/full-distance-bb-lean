import PauliBridge.CouplingReference

namespace PauliBridge.Coupling

theorem source_erasure_join (a b : List (ReferenceOp Q R))
    (xs ys : List Source.Op)
    (ha : a.map (fun op => op.physical.erase) = xs)
    (hb : b.map (fun op => op.physical.erase) = ys) :
    (a ++ b).map (fun op => op.physical.erase) = xs ++ ys := by
  rw [List.map_append, ha, hb]

theorem referenceCheck_join_matching
    (a b : List (ReferenceOp (2^QD) (2^RD)))
    (before middleLeft middleRight after : Dual.PackedResponse QD RD)
    (ha : referenceCheck a middleLeft = (before, true))
    (hb : referenceCheck b after = (middleRight, true))
    (hm : middleLeft = middleRight) :
    referenceCheck (a ++ b) after = (before, true) := by
  subst middleRight
  exact referenceCheck_join a b before middleLeft after ha hb

theorem frame_erasure_of_source (ops : List (ReferenceOp Q R))
    (atoms : List Source.Op)
    (hc : ops.map (fun op => op.physical.erase) = atoms) :
    (ops.map ReferenceOp.physical).map Op.frameOp = atoms.map Source.Op.erase := by
  have he := congrArg (List.map Source.Op.erase) hc
  simpa only [List.map_map, Op.frameOp, Function.comp_def] using he

#print axioms source_erasure_join
#print axioms referenceCheck_join_matching
#print axioms frame_erasure_of_source
end PauliBridge.Coupling
