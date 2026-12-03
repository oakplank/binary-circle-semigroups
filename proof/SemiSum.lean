import SemiPieces
import LmpWords

/-! The arithmetic is on real sums followed by the actual circle quotient.
    Three common zero places suffice to defeat a binary carry at one output digit. -/

open Set
open scoped Pointwise ENNReal Topology
namespace CantorTransfers.Semi
noncomputable section
open Classical LMP

private theorem fract_bound {x : ℝ} (hx : 0 ≤ x) : Int.fract x ≤ x := by
  apply sub_le_self
  exact_mod_cast (Int.floor_nonneg.mpr hx)

theorem power_fract (a : ℝ) (k : ℕ) :
    Int.fract ((2:ℝ)^k*Int.fract a) = Int.fract ((2:ℝ)^k*a) := by
  have he : (2:ℝ)^k*a = (((2:ℤ)^k*⌊a⌋:ℤ):ℝ) + (2:ℝ)^k*Int.fract a := by
    push_cast
    unfold Int.fract
    ring
  rw [he,Int.fract_intCast_add]

theorem add_tail (u v : Bits) (k : ℕ) :
    Int.fract ((2:ℝ)^k*Int.fract (Real.ofDigits u+Real.ofDigits v)) ≤ tail u k+tail v k := by
  obtain ⟨a,ha⟩ := digit_split (by decide : 1<2) u k
  obtain ⟨b,hb⟩ := digit_split (by decide : 1<2) v k
  norm_num only [Nat.cast_ofNat] at ha hb
  rw [power_fract,mul_add,ha,hb,show (a:ℝ)+tail u k+((b:ℝ)+tail v k) =
    ((a+b:ℤ):ℝ)+(tail u k+tail v k) by push_cast; ring,Int.fract_intCast_add]
  exact fract_bound (add_nonneg (Real.ofDigits_nonneg _) (Real.ofDigits_nonneg _))

theorem sum_hole {u v : Bits} {t H : ℕ} (hu : Hole u t (H+2)) (hv : Hole v t (H+2)) :
    Hole (Real.digits (Int.fract (Real.ofDigits u+Real.ofDigits v)) 2) t H := by
  intro j
  have h3 (w : Bits) (hw : Hole w t (H+2)) : Hole w (t+j.val) 3 := by
    intro i
    have hi := i.isLt
    have hj := j.isLt
    simpa only [Nat.add_assoc] using hw (⟨j.val+i.val,by omega⟩ : Fin (H+2))
  have h1 := hole_tail (h3 u hu)
  have h2 := hole_tail (h3 v hv)
  have h3' := add_tail u v (t+j.val)
  norm_num at h1 h2
  apply digit_small (Int.fract_nonneg _) (t+j.val)
  norm_num
  linarith

def levels (n : ℕ) : ℕ → ℕ := match n with
  | 0 => fun H => 2^(H+1)*(H+3)
  | n+1 => fun H => max (levels n H) (max (2^(H+1)*(H+n+4)) (pairBound (levels n) (H+2)))

theorem levels_mono {i j : ℕ} (h : i ≤ j) (H : ℕ) : levels i H ≤ levels j H := by
  apply monotone_nat_of_le_succ (f:=fun n => levels n H) _ h
  intro n
  exact le_max_left _ _

theorem levels_size (n H : ℕ) : 2^(H+1)*(H+n+3) ≤ levels n H := by
  cases n with
  | zero => simp [levels]
  | succ n =>
    simpa only [show H+(n+1)+3 = H+n+4 by omega] using
      (le_trans (le_max_left _ _) (le_max_right _ _) :
        2^(H+1)*(H+n+4) ≤ levels (n+1) H)

def circlePiece (n : ℕ) := circleCodes (Piece (levels n))

theorem circle_piece_closed (n : ℕ) : IsClosed (circlePiece n) :=
  ((piece_closed _).isCompact.image (circle_lipschitz.continuous.comp Real.continuous_ofDigits)).isClosed

theorem circle_piece_invariant (n : ℕ) :
    (fun x : CircleGroup => 2 • x) '' circlePiece n = circlePiece n :=
  circle_code_invariant (by decide) (invariant_piece _)

theorem piece_sum (i j : ℕ) : circlePiece i + circlePiece j ⊆ circlePiece (max i j+1) := by
  intro z hz
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩ := Set.mem_add.mp hz
  let k := max i j
  have hU : u ∈ Piece (levels k) := piece_mono (levels_mono (le_max_left ..)) hu
  have hV : v ∈ Piece (levels k) := piece_mono (levels_mono (le_max_right ..)) hv
  let x := Int.fract (Real.ofDigits u+Real.ofDigits v)
  refine ⟨Real.digits x 2,?_,?_⟩
  · intro H s _
    obtain ⟨t,hs,he,ht,hv'⟩ := common_window hU hV s (H+2)
    have hb : pairBound (levels k) (H+2) ≤ levels (k+1) H :=
      (le_max_right ..).trans (le_max_right ..)
    refine ⟨⟨t-s,by change t-s < levels (k+1) H+1; omega⟩,?_⟩
    change Hole (Real.digits x 2) (s+(t-s)) H
    rw [Nat.add_sub_of_le hs]
    exact sum_hole ht hv'
  · change toCircle (Real.ofDigits (Real.digits x 2)) = _
    rw [Real.ofDigits_digits (b:=2) (by decide) (show x ∈ Ico 0 1 from
      ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩)]
    change ((Int.fract (Real.ofDigits u+Real.ofDigits v):ℝ):CircleGroup) = _
    rw [AddCircle.coe_fract,AddCircle.coe_add]
    rfl

private theorem third_orbit (k : ℕ) :
    Int.fract ((2:ℝ)^k*(1/3)) = 1/3 ∨ Int.fract ((2:ℝ)^k*(1/3)) = 2/3 := by
  induction k with
  | zero => norm_num [Int.fract]
  | succ k ih =>
    have he := power_fract ((2:ℝ)^k*(1/3)) 1
    rw [pow_one] at he
    rw [pow_succ',mul_assoc,← he]
    rcases ih with h|h <;> rw [h] <;> norm_num [Int.fract]

theorem third_missing (n : ℕ) : toCircle (1/3) ∉ circlePiece n := by
  rintro ⟨u,hu,he⟩
  have h : Int.fract (Real.ofDigits u) = 1/3 := by
    change ((Real.ofDigits u:ℝ):CircleGroup) = ((1/3:ℝ):CircleGroup) at he
    apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(1:ℝ)) (a:=0)
      (x:=Int.fract (Real.ofDigits u)) (y:=1/3)
      ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one (Real.ofDigits u)⟩ (by norm_num)).mp
    rwa [AddCircle.coe_fract]
  obtain ⟨t,_,_,ht⟩ := window hu 0 2
  have hsmall := hole_tail ht
  obtain ⟨a,ha⟩ := digit_split (by decide : 1<2) u t
  norm_num only [Nat.cast_ofNat] at ha
  have hf : Int.fract ((2:ℝ)^t*(1/3)) ≤ 1/4 := by
    rw [← h,power_fract,ha,Int.fract_intCast_add]
    exact (fract_bound (x:=tail u t) (Real.ofDigits_nonneg _)).trans (by norm_num at hsmall; exact hsmall)
  rcases third_orbit t with ht'|ht' <;> linarith

#print axioms sum_hole
#print axioms circle_piece_closed
#print axioms circle_piece_invariant
#print axioms piece_sum
#print axioms third_missing

end
end CantorTransfers.Semi
