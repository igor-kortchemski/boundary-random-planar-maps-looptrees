module

public import BGW.RandomMaps.LabelledMobile
import all BGW.RandomMaps.LabelledMobile
import all BGW.RandomMaps.LabelledMobileAuxReconstruction

/-! # Pointing multiplicity for oriented rooted bipartite maps -/

@[expose] public section

noncomputable section

namespace PlanarMapBoundaryLooptrees.Maps.Mobiles

open BGW BGW.RandomMaps
open scoped BigOperators NNReal OrientedPointedMapCell OrientedRootedMapCell

/-- **M9.** Every oriented rooted bipartite map in the fixed size-and-unpointed-vertex cell
has exactly `K + 1` pointings. Consequently a weight depending only on the unpointed map gains
precisely the factor `K + 1` when summed over pointed maps. -/
theorem sum_pointing_multiplicity {n K : ℕ}
    (W : OrientedRootedBipartiteMap (n - 1) → ℝ≥0) :
    ∑ P : OrientedPointedMapCell n K, W (forgetPoint P.1) =
      (K + 1) * ∑ M : OrientedRootedMapCell n K, W M.1 := by
  exact sum_weight_forgetPointCell (fun M => W M.1) forgetPoint_fibre_card

end PlanarMapBoundaryLooptrees.Maps.Mobiles
