import LmpCircle
import LmpHead

/-! Digit pieces with a bound on the wait for a zero run after each one.
    A zero prepended to an input, or erasing any selection of its ones,
    preserves the very same piece. -/

open Set Filter
open scoped Pointwise BigOperators ENNReal Topology
namespace CantorTransfers.Semi
noncomputable section
open Classical LMP
abbrev Bits := Code 2

def Hole (u : Bits) (s H : ℕ) := ∀ j : Fin H, u (s+j.val) = 0

def Piece (f : ℕ → ℕ) : Set Bits :=
  {u | ∀ H s, u s ≠ 0 → ∃ d : Fin (f H+1), Hole u (s+d.val) H}

theorem hole_closed (s H : ℕ) : IsClosed {u : Bits | Hole u s H} := by
  have he : {u : Bits | Hole u s H} = ⋂ j : Fin H, {u : Bits | u (s+j.val) = 0} := by
    ext u
    simp [Hole]
  rw [he]
  exact isClosed_iInter fun j => isClosed_singleton.preimage (continuous_apply (s+j.val))

theorem piece_closed (f : ℕ → ℕ) : IsClosed (Piece f) := by
  have he : Piece f = ⋂ H : ℕ, ⋂ s : ℕ,
      ({u : Bits | u s = 0} ∪ ⋃ d : Fin (f H+1), {u : Bits | Hole u (s+d.val) H}) := by
    ext u
    simp only [Piece,mem_ofPred_eq,mem_iInter,mem_union,mem_iUnion]
    constructor
    · intro h H s
      exact or_iff_not_imp_left.mpr (h H s)
    · intro h H s hu
      exact (h H s).resolve_left hu
  rw [he]
  exact isClosed_iInter fun H => isClosed_iInter fun s =>
    (isClosed_singleton.preimage (continuous_apply s)).union
      (isClosed_iUnion_of_finite fun d => hole_closed _ _)

theorem erase {f : ℕ → ℕ} {u v : Bits} (hu : u ∈ Piece f)
    (h : ∀ i, u i = 0 → v i = 0) : v ∈ Piece f := by
  rintro H s hs
  obtain ⟨d,hd⟩ := hu H s (fun hh => hs (h s hh))
  exact ⟨d,fun j => h _ (hd j)⟩

theorem shifted {f : ℕ → ℕ} {u : Bits} (hu : u ∈ Piece f) (m : ℕ) :
    shiftCode m u ∈ Piece f := by
  rintro H s hs
  obtain ⟨d,hd⟩ := hu H (m+s) hs
  exact ⟨d,fun j => by simpa [shiftCode,Nat.add_assoc] using hd j⟩

def delay (m : ℕ) (u : Bits) : Bits := fun n => if n<m then 0 else u (n-m)

theorem delayed {f : ℕ → ℕ} {u : Bits} (hu : u ∈ Piece f) (m : ℕ) :
    delay m u ∈ Piece f := by
  rintro H s hs
  have hm : m ≤ s := le_of_not_gt (fun h => hs (if_pos h))
  have hsu : u (s-m) ≠ 0 := by simpa [delay,not_lt.mpr hm] using hs
  obtain ⟨d,hd⟩ := hu H (s-m) hsu
  refine ⟨d,fun j => ?_⟩
  have hn : ¬s+d.val+j.val < m := by omega
  simpa [delay,hn,show s+d.val+j.val-m = s-m+d.val+j.val by omega] using hd j

theorem invariant_piece (f : ℕ → ℕ) : shiftCode 1 '' Piece f = Piece f := by
  ext u
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact shifted hv 1
  · intro hu
    refine ⟨delay 1 u,delayed hu 1,funext (fun i => ?_)⟩
    simp [shiftCode,delay]

theorem piece_mono {f g : ℕ → ℕ} (h : ∀ t, f t ≤ g t) : Piece f ⊆ Piece g := by
  intro u hu H s hs
  obtain ⟨d,hd⟩ := hu H s hs
  exact ⟨⟨d.val,by have := h H; have := d.isLt; omega⟩,hd⟩

def waitBound (f : ℕ → ℕ) (H : ℕ) := H+f H

theorem window {f : ℕ → ℕ} {u : Bits} (h : u ∈ Piece f) (s H : ℕ) :
    ∃ t, s ≤ t ∧ t ≤ s+waitBound f H ∧ Hole u t H := by
  by_cases hz : Hole u s H
  · exact ⟨s,le_rfl,Nat.le_add_right ..,hz⟩
  obtain ⟨j,hj⟩ := Classical.not_forall.mp hz
  obtain ⟨d,hd⟩ := h H (s+j.val) hj
  refine ⟨s+j.val+d.val,by omega,?_,hd⟩
  unfold waitBound
  have := d.isLt
  have := j.isLt
  omega

def pairBound (f : ℕ → ℕ) (H : ℕ) := waitBound f (waitBound f H+H)+waitBound f H

theorem common_window {f : ℕ → ℕ} {u v : Bits} (hu : u ∈ Piece f)
    (hv : v ∈ Piece f) (s H : ℕ) :
    ∃ t, s ≤ t ∧ t ≤ s+pairBound f H ∧ Hole u t H ∧ Hole v t H := by
  obtain ⟨z,hzs,hze,hz⟩ := window hv s (waitBound f H+H)
  obtain ⟨t,htz,hte,ht⟩ := window hu z H
  refine ⟨t,by omega,by dsimp [pairBound]; omega,ht,fun j => ?_⟩
  have hj := j.isLt
  have h := hz (⟨t+j.val-z,by omega⟩ : Fin (waitBound f H+H))
  change v (z+(t+j.val-z)) = 0 at h
  simpa only [show z+(t+j.val-z) = t+j.val by omega] using h

theorem hole_tail {u : Bits} {s H : ℕ} (hh : Hole u s H) :
    tail u s ≤ ((2:ℝ)^H)⁻¹ := by
  have h := word_tail_identity (by decide : 1<2) u s H
  have he : atBlock u s H = 0 := funext hh
  rw [he,word_zero,Nat.cast_zero,zero_add] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm,h]
  exact Real.ofDigits_le_one _

#print axioms piece_closed
#print axioms erase
#print axioms delayed
#print axioms invariant_piece
#print axioms common_window
#print axioms hole_tail

end
end CantorTransfers.Semi
