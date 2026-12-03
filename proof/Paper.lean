import Yu13
import Yu13V1
import SemiCriterion

/-! Statements for the explicit family, in the usual additive circle.
Positive one-based positions are spelt out in the statement about v2. -/

open Set MeasureTheory
open scoped Pointwise ENNReal

namespace CantorTransfers.Semi
open LMP

theorem explicit_family :
    Monotone circlePiece ∧
    (∀ n, IsCompact (circlePiece n) ∧
      (fun x : AddCircle (1 : ℝ) => 2 • x) '' circlePiece n = circlePiece n ∧
      ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, toCircle x ∈ circlePiece n →
        (∃ D : ℕ, ∀ i, delay D (Real.digits x 2) i = 0 → Real.digits y 2 i = 0) →
        toCircle y ∈ circlePiece n) ∧
    (∀ i j, circlePiece i + circlePiece j ⊆ circlePiece (max i j + 1)) ∧
    0 ∈ E ∧ E + E = E ∧ toCircle (1 / 3) ∉ E ∧ dimH E = 1 := by
  refine ⟨?_, fun n => ⟨(circle_piece_closed n).isCompact, circle_piece_invariant n,
    fun _ hx _ hy hm hs => circle_subsequence hx hy hm hs⟩,
    piece_sum, zero_E, ?_, ?_, E_dim⟩
  · intro i j hij x hx
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨u, piece_mono (levels_mono hij) hu, rfl⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_add.mp hz
      exact add_E hx hy
    · intro hz
      exact Set.mem_add.mpr ⟨z, hz, 0, zero_E, add_zero z⟩
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact third_missing n hn

theorem positive_digit_rule (F : ℕ → Set (AddCircle (1 : ℝ)))
    (hc : ∀ n, IsClosed (F n))
    (hdigits : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ioo (0 : ℝ) 1, toCircle x ∈ F n →
      (∃ N : ℕ, 0 < N ∧
        (∀ i : ℕ, 0 < i → Real.digits y 2 (i + N - 1) = 1 → Real.digits x 2 (i - 1) = 1) ∧
        (∀ j : ℕ, 0 < j → j ≤ N - 1 → Real.digits y 2 (j - 1) = 0)) → toCircle y ∈ F n)
    (hdim : dimH (⋃ n, F n) = 1) : (⋃ n, F n) = univ :=
  Yu13.arxiv_conjecture_1_3 F hc hdigits hdim

#print axioms explicit_family
#print axioms positive_digit_rule

end CantorTransfers.Semi
