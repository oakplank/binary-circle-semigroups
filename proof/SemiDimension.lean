import SemiClock
import SemiSum

/-! A Hölder reconstruction from the actual clock-coded binary reals onto the
    unit interval gives a lower Hausdorff dimension tending to one. -/

open Set Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology
namespace CantorTransfers.Semi
noncomputable section
open Classical LMP

theorem tail_deficit {u : Bits} {t d : ℕ} (hz : u (t+d) = 0) :
    tail u t ≤ 1-((2:ℝ)^(d+1))⁻¹ := by
  have h := word_tail_identity (by decide : 1<2) u t (d+1)
  have hword := wordNat_missing (by decide : 1<2) (atBlock u t (d+1))
    ⟨⟨d,by omega⟩,by change (u (t+d)).val+1 < 2; rw [hz]; decide⟩
  have hnum : ((wordNat (d+1) (atBlock u t (d+1)):ℕ):ℝ)+1+1 ≤ (2:ℝ)^(d+1) := by
    exact_mod_cast Nat.succ_le_of_lt hword
  have hbound : tail u (t+(d+1)) ≤ 1 := Real.ofDigits_le_one _
  norm_num only [Nat.cast_ofNat] at h
  have hp : 0 < (2:ℝ)^(d+1) := by positivity
  calc
    tail u t ≤ ((2:ℝ)^(d+1)-1)/(2:ℝ)^(d+1) := by
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm]
      linarith
    _ = _ := by field_simp

private theorem live_tail {L : ℕ} (hL : 0<L) (u : Bits) (k : ℕ) :
    tail (insert L u) (live L k+1) ≤ 1-((2:ℝ)^(L+1))⁻¹ := by
  let d := L-(k%L+1)
  have hr := Nat.mod_lt k hL
  have hd : live L k+1+d = start L (k/L)+L := by dsimp [live,d]; omega
  have hzero : insert L u (live L k+1+d) = 0 := by
    rw [hd]
    apply pad_zero hL u _ _ le_rfl
    rw [start_step]
    omega
  have h := tail_deficit hzero
  have he : d+1 ≤ L+1 := by dsimp [d]; omega
  have hw : (2:ℝ)^(d+1) ≤ 2^(L+1) := pow_le_pow_right₀ (by norm_num) he
  have hi := one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(d+1)) hw
  simp only [one_div] at hi
  exact h.trans (sub_le_sub_left hi 1)

private theorem first_live {L : ℕ} (hL : 0<L) {u v : Bits} {k : ℕ}
    (hp : ∀ j<k, u j=v j) :
    ∀ i<live L k, insert L u i=insert L v i := by
  intro i hi
  by_cases h : ∃ j,live L j=i
  · obtain ⟨j,rfl⟩ := h
    rw [insert_live hL,insert_live hL]
    exact hp _ ((live_strict hL).lt_iff_lt.mp hi)
  · simp [insert,h]

def clockReal (L : ℕ) (u : Bits) := Real.ofDigits (insert L u)

private theorem physical_gap {L : ℕ} (hL : 0<L) {u v : Bits} {k : ℕ}
    (hp : ∀ j<k,u j=v j) (hd : u k ≠ v k) :
    ((2:ℝ)^(live L k))⁻¹ ≤ (2*2^(L+1):ℝ)*dist (clockReal L u) (clockReal L v) := by
  let U := insert L u
  let V := insert L v
  let l := live L k
  have hpre := first_live hL hp
  have hsum : ∑ i ∈ range l, Real.ofDigitsTerm U i =
      ∑ i ∈ range l, Real.ofDigitsTerm V i := by
    apply sum_congr rfl
    intro i hi
    simp only [Real.ofDigitsTerm,U,V,hpre i (mem_range.mp hi)]
  have hh : (2:ℝ)^(l+1)*(clockReal L u-clockReal L v) =
      ((u k).val:ℝ)-(v k).val+tail U (l+1)-tail V (l+1) := by
    change (2:ℝ)^(l+1)*(Real.ofDigits U-Real.ofDigits V)=_
    rw [Real.ofDigits_eq_sum_add_ofDigits U (l+1),Real.ofDigits_eq_sum_add_ofDigits V (l+1),
      sum_range_succ,sum_range_succ,hsum]
    have ht (w : Bits) : Real.ofDigits (fun i => w (i+(l+1))) = tail w (l+1) :=
      congrArg Real.ofDigits (funext (fun i => congrArg w (Nat.add_comm i (l+1))))
    rw [ht U,ht V]
    simp only [Real.ofDigitsTerm,Nat.cast_ofNat]
    change (2:ℝ)^(l+1)*((_+((U l).val:ℝ)*((2:ℝ)^(l+1))⁻¹+((2:ℝ)^(l+1))⁻¹*tail U (l+1))-
      (_+((V l).val:ℝ)*((2:ℝ)^(l+1))⁻¹+((2:ℝ)^(l+1))⁻¹*tail V (l+1)))=_
    rw [show U l=u k from insert_live hL u k,show V l=v k from insert_live hL v k]
    field_simp
    ring
  have htU : tail U (l+1) ≤ 1-((2:ℝ)^(L+1))⁻¹ := live_tail hL u k
  have htV : tail V (l+1) ≤ 1-((2:ℝ)^(L+1))⁻¹ := live_tail hL v k
  have hU : 0 ≤ tail U (l+1) := Real.ofDigits_nonneg _
  have hV : 0 ≤ tail V (l+1) := Real.ofDigits_nonneg _
  have hne : (u k).val ≠ (v k).val := fun h => hd (Fin.ext h)
  have hgap : ((2:ℝ)^(L+1))⁻¹ ≤ |(2:ℝ)^(l+1)*(clockReal L u-clockReal L v)| := by
    rcases lt_or_gt_of_ne hne with h|h
    · have h' : ((u k).val:ℝ)+1 ≤ (v k).val := by exact_mod_cast Nat.succ_le_of_lt h
      apply le_trans _ (neg_le_abs _)
      linarith only [hh,htU,hV,h']
    · have h' : ((v k).val:ℝ)+1 ≤ (u k).val := by exact_mod_cast Nat.succ_le_of_lt h
      apply le_trans _ (le_abs_self _)
      linarith only [hh,hU,htV,h']
  rw [abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^(l+1)),pow_succ] at hgap
  rw [← one_div,div_le_iff₀ (by positivity)] at hgap
  rw [← one_div,div_le_iff₀ (by positivity),Real.dist_eq]
  change 1 ≤ _*(2:ℝ)^l
  simp only [pow_succ] at hgap ⊢
  linarith only [hgap]

private theorem source_scale {L : ℕ} (k : ℕ) :
    ((2:ℝ)^k)⁻¹ ≤ (((2:ℝ)^(live L k))⁻¹)^((L:ℝ)/(L+2)) := by
  have h : (L:ℝ)*(live L k:ℝ) ≤ ((L:ℝ)+2)*k := by exact_mod_cast live_size L k
  have hpos : 0 < (L:ℝ)+2 := by positivity
  have he : (live L k:ℝ)*((L:ℝ)/(L+2)) ≤ k := by
    rw [← mul_div_assoc,div_le_iff₀ hpos]
    linarith
  rw [← Real.rpow_natCast (2:ℝ) k,← Real.rpow_natCast (2:ℝ) (live L k),
    ← Real.rpow_neg (by norm_num : (0:ℝ)≤2),← Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    ← Real.rpow_mul (by norm_num : (0:ℝ)≤2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  linarith

theorem clock_dimension {L : ℕ} (hL : 0<L) :
    ENNReal.ofReal ((L:ℝ)/(L+2)) ≤ dimH (range (clockReal L)) := by
  let s : ℝ≥0 := ⟨(L:ℝ)/(L+2),by positivity⟩
  have hs : 0<s := by change 0 < (L:ℝ)/(L+2); positivity
  let c : ℝ≥0 := ⟨(2:ℝ)*2^(L+1),by positivity⟩
  let K := c^(s:ℝ)
  have first {u v : Bits} (h : u ≠ v) : ∃ n, (∀ i<n, u i=v i) ∧ u n ≠ v n := by
    have hw : ∃ n,u n ≠ v n := by by_contra! hn; exact h (funext hn)
    exact ⟨Nat.find hw,fun i hi => not_ne_iff.mp (Nat.find_min hw hi),Nat.find_spec hw⟩
  have hinj : Function.Injective (clockReal L) := by
    intro u v he
    by_contra h
    obtain ⟨n,hp,hd⟩ := first h
    have hh := physical_gap hL hp hd
    rw [he,dist_self,mul_zero] at hh
    exact (not_le_of_gt (by positivity)) hh
  let f (x : ℝ) := Real.ofDigits (Function.invFun (clockReal L) x)
  have hf (u : Bits) : f (clockReal L u)=Real.ofDigits u := by
    dsimp only [f]
    rw [Function.leftInverse_invFun hinj u]
  have hH : HolderOnWith K s f (range (clockReal L)) := by
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
    rw [hf,hf,edist_nndist,edist_nndist,← ENNReal.coe_rpow_of_nonneg _ s.coe_nonneg,
      ← ENNReal.coe_mul,ENNReal.coe_le_coe]
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_mul,NNReal.coe_rpow,← dist_nndist,K]
    by_cases h : u=v
    · subst v
      simp only [dist_self]
      positivity
    obtain ⟨k,hp,hd⟩ := first h
    have hw : ((2:ℝ)^(live L k))⁻¹ ≤ (c:ℝ)*dist (clockReal L u) (clockReal L v) :=
      physical_gap hL hp hd
    rw [← Real.mul_rpow c.coe_nonneg dist_nonneg]
    refine (Real.abs_ofDigits_sub_ofDigits_le hp).trans ?_
    exact (source_scale k).trans (Real.rpow_le_rpow (by positivity) hw s.coe_nonneg)
  have hit : Icc (0:ℝ) 1 ⊆ f '' range (clockReal L) := by
    intro x hx
    obtain ⟨u,_,hu⟩ := Real.ofDigits_SurjOn (b:=2) (by decide) hx
    exact ⟨_,⟨u,rfl⟩,(hf u).trans hu⟩
  have hI : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_nonempty_interior (by rw [interior_Icc]; exact ⟨1/2,by norm_num⟩)]
    simp
  have hh := (dimH_mono hit).trans (hH.dimH_image_le hs)
  rw [hI] at hh
  have hout := (ENNReal.le_div_iff_mul_le (b:=(s:ℝ≥0∞))
    (Or.inl (ENNReal.coe_ne_zero.mpr hs.ne')) (Or.inl ENNReal.coe_ne_top)).mp hh
  change ENNReal.ofReal (s:ℝ) ≤ _
  rw [ENNReal.ofReal_coe_nnreal]
  simpa only [one_mul] using hout

#print axioms physical_gap
#print axioms clock_dimension

end
end CantorTransfers.Semi
