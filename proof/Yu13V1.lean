import SemiQuestion

/-! The unnumbered spectral-gap proposal in arXiv v1, section 7, page 8.
    Theorem 5.6 in that version uses addition modulo one. -/

open Set MeasureTheory
open scoped Pointwise

namespace CantorTransfers.Semi.Yu13
open LMP

/-- A proper, sum-stable countable union of closed forward-doubling-invariant
    pieces can have Hausdorff dimension one. Sum stability holds with equality. -/
theorem v1_spectral_gap_counterexample :
    ∃ F : ℕ → Set CircleGroup, (∀ n, IsClosed (F n) ∧
      (fun x : CircleGroup => 2 • x) '' F n ⊆ F n) ∧
      ((⋃ n, F n) + (⋃ n, F n) = ⋃ n, F n) ∧
      toCircle (1/3) ∉ (⋃ n, F n) ∧ dimH (⋃ n, F n) = 1 := by
  obtain ⟨F, hF, _, hzero, hadd, hthird, hdim⟩ := proper_full_dimension_semigroup
  refine ⟨F, fun n => ⟨(hF n).1.isClosed, (hF n).2.1.le⟩, ?_, hthird, hdim⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hz
    exact hadd x hx y hy
  · intro hz
    exact Set.mem_add.mpr ⟨z, hz, 0, hzero, add_zero z⟩

#print axioms v1_spectral_gap_counterexample

end CantorTransfers.Semi.Yu13
