import FormalConjectures.WrittenOnTheWallII.Test

open Polynomial Matrix SimpleGraph WrittenOnTheWallII.Test

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_cvetkovic := by
  have h : (C6.adjMatrix ℝ).charpoly = (({2, -2, 1, 1, -1, -1} : Multiset ℝ).map (X - C ·)).prod := by
    simp [Matrix.charpoly, Matrix.charmatrix, adjMatrix_apply, cycleGraph_adj,
      Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, map_ofNat]
    ring
  unfold cvetkovic
  rw [h, roots_multiset_prod_X_sub_C]
  simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton]