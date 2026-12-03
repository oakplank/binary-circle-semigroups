import SemiQuestion

/-! A finite sum of a compact hereditary digit shift contains 1/3 exactly
    when some finite sum fills the circle. All sums below are actual sums. -/

open Set Filter MeasureTheory
open scoped Pointwise BigOperators Topology
namespace CantorTransfers.Semi
noncomputable section
open Classical LMP

def Hereditary (X : Set Bits) := ∀ u ∈ X, ∀ v : Bits,
    (∀ k, u k = 0 → v k = 0) → v ∈ X

def Forward (X : Set Bits) := ∀ u ∈ X, ∀ k, shiftCode k u ∈ X

def BoundedGaps (u : Bits) (H : ℕ) := ∀ s, ∃ j : Fin H, u (s+j.val) ≠ 0

def Sums (K : Set CircleGroup) (H : ℕ) : Set CircleGroup :=
  {x | ∃ g : Fin H → CircleGroup, (∀ j, g j ∈ K) ∧ ∑ j, g j = x}

theorem no_bounded_gaps {X : Set Bits} (hc : IsCompact X) (hs : Forward X)
    (h : ¬∃ u ∈ X, ∃ H, BoundedGaps u H) :
    ∃ f, X ⊆ Piece f := by
  have every (H : ℕ) (u : Bits) (hu : u ∈ X) : ∃ t, Hole u t H := by
    by_contra! hn
    apply h
    refine ⟨u,hu,H,fun s => ?_⟩
    exact Classical.not_forall.mp (hn s)
  have hbound (H : ℕ) : ∃ N : ℕ, ∀ u ∈ X, ∃ t ≤ N, Hole u t H := by
    let U (t : ℕ) := {u : Bits | Hole u t H}
    have hopen (t : ℕ) : IsOpen (U t) := by
      change IsOpen {u : Bits | ∀ j : Fin H, u (t+j.val) = 0}
      rw [show {u : Bits | ∀ j : Fin H, u (t+j.val) = 0} =
        ⋂ j : Fin H, {u : Bits | u (t+j.val) = 0} by ext; simp]
      apply isOpen_iInter_of_finite
      intro j
      exact (isOpen_discrete ({0} : Set (Fin 2))).preimage
        (show Continuous (fun u : Bits => u (t+j.val)) from continuous_apply _)
    obtain ⟨T,hT⟩ := hc.elim_finite_subcover U hopen
      (fun u hu => let ⟨t,ht⟩ := every H u hu; mem_iUnion.mpr ⟨t,ht⟩)
    refine ⟨T.sup id,fun u hu => ?_⟩
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hT hu)
    obtain ⟨hj,hj'⟩ := mem_iUnion.mp ht
    exact ⟨t,Finset.le_sup (f:=id) hj,hj'⟩
  choose f hf using hbound
  refine ⟨f,fun u hu H s _ => ?_⟩
  obtain ⟨t,ht,hw⟩ := hf H _ (hs u hu s)
  exact ⟨⟨t,by omega⟩,fun j => by simpa [shiftCode,Nat.add_assoc] using hw j⟩

theorem full_of_bounded_gaps {X : Set Bits} (hh : Hereditary X) (hs : Forward X)
    {u : Bits} (hu : u ∈ X) {H : ℕ} (hp : BoundedGaps u H) :
    Sums (circleCodes X) H = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨x,hx,hz⟩ := AddCircle.eq_coe_Ico z
  let w := Real.digits x 2
  choose pick hpick using hp
  let a (j : Fin H) (n : ℕ) : Fin 2 := if j=pick n then w n else 0
  have hva (j : Fin H) : a j ∈ X := by
    apply hh _ (hs u hu j.val)
    intro n hn
    by_cases he : j=pick n
    · subst j
      exact (hpick n (by simpa [shiftCode,Nat.add_comm] using hn)).elim
    · simp [a,he]
  have hsum (n : ℕ) : ∑ j : Fin H, Real.ofDigitsTerm (a j) n = Real.ofDigitsTerm w n := by
    rw [Finset.sum_eq_single (pick n)]
    · simp [a,Real.ofDigitsTerm]
    · intro j _ hj
      simp [a,hj,Real.ofDigitsTerm]
    · simp
  have ht : HasSum (fun n => ∑ j : Fin H, Real.ofDigitsTerm (a j) n)
      (∑ j : Fin H, Real.ofDigits (a j)) :=
    hasSum_sum fun j _ => Real.summable_ofDigitsTerm.hasSum
  simp_rw [hsum] at ht
  have he : ∑ j : Fin H, Real.ofDigits (a j) = x :=
    ht.unique (Real.hasSum_ofDigitsTerm_digits x (by decide : 1 < 2) hx)
  refine ⟨fun j => toCircle (Real.ofDigits (a j)),fun j => ⟨a j,hva j,rfl⟩,?_⟩
  change (∑ j : Fin H, ((Real.ofDigits (a j):ℝ):CircleGroup)) = z
  rw [← hz,← he]
  exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℝ)))
    (fun j : Fin H => Real.ofDigits (a j)) Finset.univ).symm

def P : Set CircleGroup := {z | ∃ f : ℕ → ℕ, z ∈ circleCodes (Piece f)}

theorem zero_P : (0:CircleGroup) ∈ P := by
  obtain ⟨n,hn⟩ := mem_iUnion.mp zero_E
  exact ⟨_,hn⟩

theorem add_P {x y : CircleGroup} (hx : x ∈ P) (hy : y ∈ P) : x+y ∈ P := by
  obtain ⟨f,u,hu,rfl⟩ := hx
  obtain ⟨g,v,hv,rfl⟩ := hy
  let b (H : ℕ) := max (f H) (g H)
  let z := Int.fract (Real.ofDigits u+Real.ofDigits v)
  refine ⟨fun H => pairBound b (H+2),Real.digits z 2,?_,?_⟩
  · intro H s _
    obtain ⟨t,ht,hb,hu',hv'⟩ := common_window
      (piece_mono (fun H => le_max_left (f H) (g H)) hu)
      (piece_mono (fun H => le_max_right (f H) (g H)) hv) s (H+2)
    change t ≤ s+pairBound b (H+2) at hb
    refine ⟨⟨t-s,by change t-s < pairBound b (H+2)+1; omega⟩,?_⟩
    change Hole (Real.digits z 2) (s+(t-s)) H
    rw [Nat.add_sub_of_le ht]
    exact sum_hole hu' hv'
  · change toCircle (Real.ofDigits (Real.digits z 2)) = _
    rw [Real.ofDigits_digits (b:=2) (by decide) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩]
    change ((Int.fract (Real.ofDigits u+Real.ofDigits v):ℝ):CircleGroup) = _
    rw [AddCircle.coe_fract,AddCircle.coe_add]
    rfl

theorem power_small_P {z : CircleGroup} (hz : z ∈ P) {x : ℝ} (he : toCircle x=z)
    (s H : ℕ) : ∃ t ≥ s, Int.fract ((2:ℝ)^t*x) ≤ ((2:ℝ)^H)⁻¹ := by
  obtain ⟨f,u,hu,rfl⟩ := hz
  have hfrac : Int.fract x = Int.fract (Real.ofDigits u) := by
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0)
      (x:=Int.fract x) (y:=Int.fract (Real.ofDigits u))
      ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one x⟩
      ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one (Real.ofDigits u)⟩).mp
    rw [AddCircle.coe_fract,AddCircle.coe_fract]
    exact he
  obtain ⟨t,ht,_,hz'⟩ := window hu s H
  refine ⟨t,ht,?_⟩
  rw [← power_fract x,hfrac,power_fract]
  obtain ⟨k,hk⟩ := digit_split (by decide : 1<2) u t
  norm_num only [Nat.cast_ofNat] at hk
  rw [hk,Int.fract_intCast_add]
  refine le_trans (sub_le_self _ ?_) (hole_tail hz')
  exact_mod_cast (Int.floor_nonneg.mpr (Real.ofDigits_nonneg _) : 0 ≤ ⌊tail u t⌋)

theorem third_not_P : toCircle (1/3) ∉ P := by
  intro h
  obtain ⟨t,_,ht⟩ := power_small_P h rfl 0 2
  have alt (n : ℕ) : Int.fract ((2:ℝ)^n*(1/3))=1/3 ∨ Int.fract ((2:ℝ)^n*(1/3))=2/3 := by
    induction n with
    | zero => norm_num [Int.fract]
    | succ n ih =>
      have he := power_fract ((2:ℝ)^n*(1/3)) 1
      rw [pow_one] at he
      rw [pow_succ',mul_assoc,← he]
      rcases ih with h|h <;> rw [h] <;> norm_num [Int.fract]
  norm_num at ht
  rcases alt t with h'|h' <;> linarith

theorem third_test {X : Set Bits} (hc : IsCompact X) (hh : Hereditary X) (hs : Forward X) :
    (∃ n, toCircle (1/3) ∈ Sums (circleCodes X) n) ↔
    ∃ n, Sums (circleCodes X) n = univ := by
  constructor
  · rintro ⟨n,g,hg,he⟩
    by_contra! h
    have hno : ¬∃ u ∈ X, ∃ H, BoundedGaps u H := by
      rintro ⟨u,hu,H,hH⟩
      exact h H (full_of_bounded_gaps hh hs hu hH)
    obtain ⟨f,hf⟩ := no_bounded_gaps hc hs hno
    have hG (i : Fin n) : g i ∈ P := by
      obtain ⟨u,hu,he'⟩ := hg i
      exact ⟨f,u,hf hu,he'⟩
    let M : AddSubmonoid CircleGroup :=
      { carrier := P, zero_mem' := zero_P, add_mem' := fun hx hy => add_P hx hy }
    have hsum : ∑ i, g i ∈ M := M.sum_mem fun j _ => hG j
    exact third_not_P (he ▸ hsum : toCircle (1/3) ∈ M)
  · rintro ⟨n,hn⟩
    exact ⟨n,hn ▸ mem_univ _⟩

#print axioms no_bounded_gaps
#print axioms full_of_bounded_gaps
#print axioms add_P
#print axioms power_small_P
#print axioms third_test

end
end CantorTransfers.Semi
