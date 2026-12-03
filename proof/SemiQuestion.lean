import SemiDimension

/-! A proper full-dimensional countable union of compact doubling-invariant
    pieces, closed under addition and under zero-prefix binary subsequences. -/

open Set Filter MeasureTheory
open scoped ENNReal NNReal Pointwise Topology
namespace CantorTransfers.Semi
noncomputable section
open Classical LMP

def E : Set CircleGroup := ⋃ n : ℕ, circlePiece n

theorem zero_E : 0 ∈ E := by
  apply mem_iUnion.mpr
  refine ⟨0,0,fun H s h => (h rfl).elim,?_⟩
  change toCircle (Real.ofDigits (0 : Bits)) = 0
  simp [Real.ofDigits,Real.ofDigitsTerm,toCircle]

theorem add_E {x y : CircleGroup} (hx : x ∈ E) (hy : y ∈ E) : x+y ∈ E := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact mem_iUnion.mpr ⟨_,piece_sum i j (Set.mem_add.mpr ⟨x,hi,y,hj,rfl⟩)⟩

theorem E_dim : dimH E = 1 := by
  have hcap := @clock_dimension
  have hbound (n : ℕ) : ENNReal.ofReal (((n:ℝ)+1)/(n+3)) ≤ dimH E := by
    have hL : 0 < n+1 := by omega
    have hsub : range (clockReal (n+1)) ⊆ Real.ofDigits '' Piece (levels (n+1)) := by
      rintro _ ⟨u,rfl⟩
      refine ⟨insert _ u,piece_mono (fun H => ?_) (insert_piece hL u),rfl⟩
      simpa only [levelsClock,pow_succ',Nat.mul_assoc] using levels_size (n+1) H
    have h := (hcap hL).trans (dimH_mono hsub)
    rw [← circle_code_dimension] at h
    refine le_trans ?_ (h.trans (dimH_mono (subset_iUnion circlePiece (n+1))))
    apply le_of_eq
    congr 1
    push_cast
    ring_nf
  have hr : Tendsto (fun n : ℕ => (2:ℝ)/((n:ℝ)+3)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 3)
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(n+3)) atTop (𝓝 1) := by
    convert (tendsto_const_nhds (x:=(1:ℝ))).sub hr using 1
    · ext n
      have hp : 0 < (n:ℝ)+3 := by positivity
      field_simp
      ring
    · simp
  apply le_antisymm
  · have hs : E ⊆ toCircle '' Icc 0 1 := by
      rintro x hx
      obtain ⟨_,u,_,rfl⟩ := mem_iUnion.mp hx
      exact ⟨_,⟨Real.ofDigits_nonneg u,Real.ofDigits_le_one u⟩,rfl⟩
    have hI : dimH (Icc (0:ℝ) 1) = 1 := by
      rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact ⟨1/2,by norm_num⟩)]
      simp
    exact (dimH_mono hs).trans ((circle_lipschitz.dimH_image_le _).trans_eq hI)
  · have h := le_of_tendsto_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
        (tendsto_const_nhds (x:=dimH E)) (Eventually.of_forall hbound)
    simpa using h

private theorem tail_strict {f : ℕ → ℕ} {u : Bits} (hu : u ∈ Piece f) (t : ℕ) :
    tail u t < 1 := by
  obtain ⟨z,hz,_,hh⟩ := window hu t 1
  let d := z-t
  have hzero : u (t+d)=0 := by simpa [d,Nat.add_sub_of_le hz] using hh (0:Fin 1)
  have h := tail_deficit hzero
  exact h.trans_lt (sub_lt_self _ (by positivity))

theorem piece_canonical {f : ℕ → ℕ} {u : Bits} (hu : u ∈ Piece f) :
    Real.digits (Real.ofDigits u) 2 = u := by
  funext n
  have he := word_tail_identity (by decide : 1<2) u 0 (n+1)
  have hx : tail u 0=Real.ofDigits u := by simp [tail]
  rw [hx,Nat.zero_add] at he
  norm_num only [Nat.cast_ofNat] at he
  have hf : ⌊Real.ofDigits u*(2:ℝ)^(n+1)⌋₊ = wordNat (n+1) (atBlock u 0 (n+1)) := by
    apply Nat.floor_eq_on_Ico
    rw [mul_comm,he]
    constructor
    · exact le_add_of_nonneg_right (Real.ofDigits_nonneg _)
    · linarith [tail_strict hu (n+1)]
  apply Fin.ext
  change ⌊Real.ofDigits u*(2:ℝ)^(n+1)⌋₊ % 2 = (u n).val
  rw [hf,wordNat,Nat.mul_add_mod]
  simp [atBlock,Nat.mod_eq_of_lt (u n).isLt]

def ZeroSubsequence (x y : ℝ) : Prop :=
  ∃ D : ℕ, ∀ i, delay D (Real.digits x 2) i=0 → Real.digits y 2 i=0

theorem circle_subsequence {n : ℕ} {x y : ℝ} (hx : x ∈ Ico 0 1) (hy : y ∈ Ico 0 1)
    (hm : toCircle x ∈ circlePiece n) (hsub : ZeroSubsequence x y) :
    toCircle y ∈ circlePiece n := by
  obtain ⟨u,hu,he⟩ := hm
  have h1 : Real.ofDigits u < 1 := by simpa [tail] using tail_strict hu 0
  have hx' : Real.ofDigits u = x := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0)
      (by simpa using (show Real.ofDigits u ∈ Ico 0 1 from ⟨Real.ofDigits_nonneg _,h1⟩))
      (by simpa using hx)).mp he
  obtain ⟨D,hd⟩ := hsub
  rw [← hx',piece_canonical hu] at hd
  exact ⟨Real.digits y 2,erase (delayed hu D) hd,congrArg toCircle (Real.ofDigits_digits (by decide) hy)⟩

/-- Every comparison uses canonical real binary digits, with the relative
    delay filled by zeros. The explicit point 1/3 is outside the semigroup. -/
theorem proper_full_dimension_semigroup :
    ∃ (F : ℕ → Set (AddCircle (1:ℝ))), (∀ n, IsCompact (F n) ∧
      (fun x : CircleGroup => 2 • x) '' F n = F n ∧
      ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, toCircle x ∈ F n →
        ZeroSubsequence x y → toCircle y ∈ F n) ∧
      (∀ i j, F i+F j ⊆ F (max i j+1)) ∧
      (0 : CircleGroup) ∈ ⋃ n,F n ∧
      (∀ x ∈ ⋃ n,F n, ∀ y ∈ ⋃ n,F n, x+y ∈ ⋃ n,F n) ∧
      toCircle (1/3) ∉ (⋃ n,F n) ∧ dimH (⋃ n,F n) = 1 := by
  exact ⟨circlePiece,fun n => ⟨(circle_piece_closed n).isCompact,circle_piece_invariant n,
    fun _ hx _ hy => circle_subsequence hx hy⟩,piece_sum,zero_E,fun _ hx _ hy => add_E hx hy,
    fun h => (mem_iUnion.mp h).elim (fun n hn => third_missing n hn),E_dim⟩

#print axioms E_dim
#print axioms piece_canonical
#print axioms circle_subsequence
#print axioms proper_full_dimension_semigroup

end
end CantorTransfers.Semi
