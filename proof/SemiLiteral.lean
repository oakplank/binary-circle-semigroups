import SemiQuestion

/-! Literal one-based free junction in the quoted arXiv definition.
    The zero-index D below corresponds to N-1 in the paper. -/
open Set Filter MeasureTheory
open scoped Topology
namespace CantorTransfers.Semi
noncomputable section
open Classical LMP

def FreeJunction (x y : ℝ) := ∃ D : ℕ,
  (∀ j < D, Real.digits y 2 j = 0) ∧
  ∀ i, Real.digits x 2 i = 0 → Real.digits y 2 (i+D+1) = 0

private theorem finite_piece {u : Bits} {N : ℕ} (hz : ∀ n ≥ N, u n=0) :
    u ∈ Piece (fun _ => N) := by
  intro H s _
  refine ⟨⟨N,Nat.lt_succ_self _⟩,fun j => ?_⟩
  exact hz (s+N+j.val) (by omega)

private theorem finite_digits_lt {u : Bits} {N : ℕ} (hz : ∀ n ≥ N, u n=0) :
    Real.ofDigits u < 1 := by
  have h := tail_deficit (show u (0+N)=0 by simpa using hz N le_rfl)
  simp only [tail,zero_add] at h
  exact h.trans_lt (sub_lt_self _ (by positivity))

theorem literal_closed_piece {F : Set CircleGroup} (hF : IsClosed F) (hne : F.Nonempty)
    (hsub : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1,
      toCircle x ∈ F → FreeJunction x y → toCircle y ∈ F) : F = univ := by
  have hzero : toCircle 0 ∈ F := by
    obtain ⟨z,hz⟩ := hne
    obtain ⟨x,hx,hzx⟩ := AddCircle.eq_coe_Ico z
    apply hsub x hx 0 (by norm_num) (by simpa [toCircle,hzx] using hz)
    exact ⟨0,by simp,fun i _ => by simp [Real.digits]⟩
  have finite (n : ℕ) (u : Bits) (hz : ∀ i ≥ n, u i=0) : toCircle (Real.ofDigits u) ∈ F := by
    induction n generalizing u with
    | zero =>
      have he : u=0 := funext fun j => hz _ (Nat.zero_le j)
      simpa [he,Real.ofDigits,Real.ofDigitsTerm] using hzero
    | succ n ih =>
      let v := shiftCode 1 u
      have hv : ∀ j ≥ n, v j=0 := by
        intro j hj
        exact hz (1+j) (by omega)
      apply hsub (Real.ofDigits v) ⟨Real.ofDigits_nonneg _,finite_digits_lt hv⟩
        (Real.ofDigits u) ⟨Real.ofDigits_nonneg _,finite_digits_lt hz⟩ (ih _ hv)
      refine ⟨0,by simp,?_⟩
      rw [piece_canonical (finite_piece hv),piece_canonical (finite_piece hz)]
      intro i hi
      simpa [v,shiftCode,Nat.add_comm] using hi
  apply eq_univ_of_forall
  intro z
  obtain ⟨x,hx,hzx⟩ := AddCircle.eq_coe_Ico z
  let u := Real.digits x 2
  let v (N j : ℕ) : Fin 2 := if j<N then u j else 0
  have hseq : Tendsto v atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop j] with N hN
    simp [v,hN]
  have ht := (circle_lipschitz.continuous.comp Real.continuous_ofDigits).continuousAt.tendsto.comp hseq
  have hmem : toCircle (Real.ofDigits u) ∈ F := hF.mem_of_tendsto ht <|
    Eventually.of_forall fun N => finite N _ (fun i hi => by simp [v,not_lt.mpr hi])
  simpa [u,Real.ofDigits_digits (by decide : 1<2) hx,toCircle,hzx] using hmem

#print axioms literal_closed_piece

end
end CantorTransfers.Semi
