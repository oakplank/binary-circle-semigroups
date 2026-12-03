import SemiLiteral

/-! Yu's arXiv v2 uses positive digit positions. Translate that formula literally.
    The final theorem also works if the notation ℝ⁺ excludes zero. -/

open Set MeasureTheory
open scoped ENNReal Pointwise Topology

namespace CantorTransfers.Semi.Yu13
noncomputable section
open LMP

/-- Position 1 is the first fractional bit. Only positive positions occur below. -/
def bitAt (x : ℝ) (i : ℕ) : Fin 2 := Real.digits x 2 (i - 1)

def ArxivSubsequence (x y : ℝ) : Prop :=
  ∃ N : ℕ, 0 < N ∧
    (∀ i : ℕ, 0 < i → bitAt y (i + N) = 1 → bitAt x i = 1) ∧
    (∀ j : ℕ, 0 < j → j ≤ N - 1 → bitAt y j = 0)

theorem arxiv_iff_free (x y : ℝ) :
    ArxivSubsequence x y ↔ FreeJunction x y := by
  have bits (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> decide
  constructor
  · rintro ⟨N, hN, htail, hhead⟩
    refine ⟨N - 1, ?_, ?_⟩
    · intro j hj
      simpa [bitAt] using hhead (j+1) (by omega) (by omega)
    · intro i hi
      rcases bits (Real.digits y 2 (i + (N - 1) + 1)) with h | h
      · exact h
      have e : i + 1 + N - 1 = i + (N - 1) + 1 := by omega
      have hx := htail (i+1) (by omega) (by simpa [bitAt, e] using h)
      simp [bitAt, hi] at hx
  · rintro ⟨D, hhead, htail⟩
    refine ⟨D+1, by omega, ?_, ?_⟩
    · intro i hi hy
      rcases bits (bitAt x i) with h | h
      · have hz := htail (i-1) h
        have e : i - 1 + D + 1 = i + (D + 1) - 1 := by omega
        simp [bitAt, ← e, hz] at hy
      · exact h
    · intro j hj hjD
      exact hhead (j-1) (by omega)

/-- For representatives in [0,1), every nonempty closed piece is the whole circle. -/
theorem arxiv_closed_piece {F : Set CircleGroup} (hc : IsClosed F) (hne : F.Nonempty)
    (hr : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1,
      toCircle x ∈ F → ArxivSubsequence x y → toCircle y ∈ F) : F = univ :=
  literal_closed_piece hc hne (fun x hx y hy hF h => hr x hx y hy hF ((arxiv_iff_free x y).2 h))

private theorem coe_ne_zero {x : ℝ} (hx : x ∈ Ioo 0 1) : toCircle x ≠ 0 := by
  intro h
  have heq : (x : AddCircle (1:ℝ)) = ((0:ℝ) : AddCircle (1:ℝ)) := by simpa [toCircle] using h
  have hx' : x ∈ Ico (0:ℝ) (0+1) := by simpa using (show x ∈ Ico (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩)
  exact hx.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0) hx' (by norm_num)).mp heq)

/-- Only positive inputs and outputs may be compared. A positive seed still suffices. -/
theorem arxiv_positive_piece {F : Set CircleGroup} (hc : IsClosed F)
    {a : ℝ} (ha : a ∈ Ioo 0 1) (hFa : toCircle a ∈ F)
    (hr : ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
      toCircle x ∈ F → ArxivSubsequence x y → toCircle y ∈ F) : F = univ := by
  have hall : F ∪ {0} = univ := by
    apply literal_closed_piece (hc.union isClosed_singleton) ⟨_, Or.inl hFa⟩
    intro x hx y hy hxF hxy
    rcases hy.1.eq_or_lt with e | hpos
    · exact Or.inr (by simp [← e, toCircle])
    left
    have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hpos, hy.2⟩
    rcases hx.1.eq_or_lt with e | hposx
    · subst x
      obtain ⟨D, hh, ht⟩ := hxy
      apply hr a ha y hy' hFa ((arxiv_iff_free a y).2 ?_)
      exact ⟨D, hh, fun i _ => ht i (by simp [Real.digits])⟩
    · have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hposx, hx.2⟩
      exact hr x hx' y hy' (hxF.resolve_right (coe_ne_zero hx')) ((arxiv_iff_free x y).2 hxy)
  have hinterior : Ioo (0:ℝ) 1 ⊆ toCircle ⁻¹' F := by
    intro x hx
    have hm : toCircle x ∈ F ∪ {0} := by rw [hall]; trivial
    exact hm.resolve_right (coe_ne_zero hx)
  have hclosure := closure_minimal hinterior (hc.preimage circle_lipschitz.continuous)
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hclosure
  have h0 : (0 : CircleGroup) ∈ F := by
    simpa [toCircle] using (hclosure (show (0:ℝ) ∈ Icc 0 1 by norm_num))
  simpa [union_eq_left.mpr (singleton_subset_iff.mpr h0)] using hall

/-- Countable pieces as in v2. Full dimension supplies a nonzero member of one piece.
    Neither doubling nor addition is needed for this implication. -/
theorem arxiv_conjecture_1_3 (F : ℕ → Set CircleGroup) (hc : ∀ n, IsClosed (F n))
    (hr : ∀ n, ∀ x ∈ Ioo (0:ℝ) 1, ∀ y ∈ Ioo (0:ℝ) 1,
      toCircle x ∈ F n → ArxivSubsequence x y → toCircle y ∈ F n)
    (hdim : dimH (⋃ n, F n) = 1) : (⋃ n, F n) = univ := by
  have hns : ¬(⋃ n, F n) ⊆ ({0} : Set CircleGroup) := by
    intro hs
    have h := dimH_mono hs
    rw [hdim, dimH_singleton] at h
    norm_num at h
  obtain ⟨z, hz, hne⟩ := Set.not_subset.mp hns
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  obtain ⟨x, hx, hxz⟩ := AddCircle.eq_coe_Ico z
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hxz.symm)
  have hFn := arxiv_positive_piece (hc n) (a:=x) ⟨lt_of_le_of_ne hx.1 hx0.symm, hx.2⟩
    (by simpa [toCircle, hxz] using hn) (hr n)
  exact eq_univ_of_forall (fun y => mem_iUnion.mpr ⟨n, by simp [hFn]⟩)

/-- Adding one leading zero gives ordinary halving of the representative in [0,1). -/
theorem half_is_zero_subsequence {x : ℝ} (hx : x ∈ Ico 0 1) : ZeroSubsequence x (x / 2) := by
  refine ⟨1, ?_⟩
  intro i hi
  cases i with
  | zero =>
    have hf : ⌊x⌋₊ = 0 := by
      apply Nat.floor_eq_on_Ico
      simpa using hx
    apply Fin.ext
    change ⌊x / 2 * (2 : ℝ) ^ (0 + 1)⌋₊ % 2 = 0
    rw [show x / 2 * (2 : ℝ) ^ (0 + 1) = x by ring, hf]
  | succ i =>
    have hz : Real.digits x 2 i = 0 := by simpa [delay] using hi
    rw [← hz]
    apply Fin.ext
    change ⌊x / 2 * (2 : ℝ) ^ (i + 1 + 1)⌋₊ % 2 = ⌊x * (2 : ℝ) ^ (i + 1)⌋₊ % 2
    rw [show x / 2 * (2 : ℝ) ^ (i + 1 + 1) = x * (2 : ℝ) ^ (i + 1) by
      rw [pow_succ]
      ring]

/-- The counterexample with v2's explicitly stated condition (3′). -/
theorem halving_counterexample :
    ∃ F : ℕ → Set CircleGroup, (∀ n, IsCompact (F n) ∧
      (fun x : CircleGroup => 2 • x) '' F n = F n ∧
      ∀ x ∈ Ico (0:ℝ) 1, toCircle x ∈ F n → toCircle (x/2) ∈ F n) ∧
      (∀ i j, F i + F j ⊆ F (max i j + 1)) ∧
      toCircle (1/3) ∉ (⋃ n, F n) ∧ dimH (⋃ n, F n) = 1 := by
  obtain ⟨F, hF, hsum, _, _, hthird, hdim⟩ := proper_full_dimension_semigroup
  refine ⟨F, fun n => ⟨(hF n).1, (hF n).2.1, ?_⟩, hsum, hthird, hdim⟩
  intro x hx hxF
  have hy : x / 2 ∈ Ico (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (hF n).2.2 x hx (x/2) hy hxF (half_is_zero_subsequence hx)

#print axioms arxiv_iff_free
#print axioms arxiv_closed_piece
#print axioms arxiv_positive_piece
#print axioms arxiv_conjecture_1_3
#print axioms half_is_zero_subsequence
#print axioms halving_counterexample

end
end CantorTransfers.Semi.Yu13
