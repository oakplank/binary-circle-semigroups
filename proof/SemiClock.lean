import SemiPieces
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Insert one zero after each L-bit block, and v₂(n) more after block n.
    The cumulative inserted valuation is at most n by Legendre's formula. -/

open Set Filter
open scoped ENNReal Topology
namespace CantorTransfers.Semi
noncomputable section
open Classical LMP

def start (L n : ℕ) := (L+1)*n+padicValNat 2 n.factorial

theorem start_step (L n : ℕ) :
    start L (n+1) = start L n + L + 1 + padicValNat 2 (n+1) := by
  simp only [start,Nat.factorial_succ,padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.mul_add,Nat.mul_one,Nat.succ_eq_add_one]
  omega

theorem start_strict (L : ℕ) : StrictMono (start L) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [start_step]
  omega

theorem start_bound (L n : ℕ) : start L n ≤ (L+2)*n := by
  have h := padicValNat_factorial_le 2 n
  dsimp [start]
  nlinarith

def live (L k : ℕ) := start L (k/L)+k%L

theorem live_strict {L : ℕ} (hL : 0<L) : StrictMono (live L) := by
  intro i j hij
  have hi := Nat.mod_lt i hL
  have hj := Nat.mod_lt j hL
  have hd : i/L ≤ j/L := Nat.div_le_div_right hij.le
  by_cases h : i/L=j/L
  · have ha := Nat.div_add_mod i L
    have hb := Nat.div_add_mod j L
    rw [h] at ha
    simp only [live,h]
    omega
  · have hlt : i/L+1 ≤ j/L := by omega
    have hm := (start_strict L).monotone hlt
    rw [start_step] at hm
    dsimp [live]
    omega

theorem live_size (L k : ℕ) : L*live L k ≤ (L+2)*k := by
  have hs := Nat.mul_le_mul_left L (start_bound L (k/L))
  have hn := Nat.div_add_mod k L
  calc
    _ = L*start L (k/L)+L*(k%L) := by simp [live,Nat.mul_add]
    _ ≤ L*((L+2)*(k/L))+(L+2)*(k%L) := Nat.add_le_add hs (Nat.mul_le_mul_right _ (by omega))
    _ = (L+2)*(k%L+L*(k/L)) := by ring
    _ = (L+2)*k := by rw [Nat.add_comm (k%L),hn]

def insert (L : ℕ) (u : Bits) : Bits := fun i =>
  if h : ∃ k, live L k=i then u (Classical.choose h) else 0

theorem insert_live {L : ℕ} (hL : 0<L) (u : Bits) (k : ℕ) :
    insert L u (live L k) = u k := by
  have h : ∃ j,live L j=live L k := ⟨k,rfl⟩
  simp only [insert,dif_pos h]
  exact congrArg u ((live_strict hL).injective (Classical.choose_spec h))

theorem pad_zero {L : ℕ} (hL : 0<L) (u : Bits) (n i : ℕ)
    (hi : start L n + L ≤ i) (he : i<start L (n+1)) : insert L u i = 0 := by
  have h : ¬∃ k,live L k=i := by
    rintro ⟨k,rfl⟩
    have hr := Nat.mod_lt k hL
    rcases le_or_gt (k/L) n with h|h
    · have hh := (start_strict L).monotone h
      dsimp [live] at hi
      omega
    · have hh := (start_strict L).monotone (show n+1 ≤ k/L by omega)
      dsimp [live] at he
      omega
  simp [insert,h]

theorem seek_long (L H n k : ℕ) (hend : H ≤ padicValNat 2 (n+k+1)) :
    ∃ i, n ≤ i ∧ H ≤ padicValNat 2 (i+1) ∧ start L i ≤ start L n + k*(L+1+H) := by
  induction k generalizing n with
  | zero => exact ⟨n,le_rfl,by simpa using hend,by simp⟩
  | succ k ih =>
    by_cases h : H ≤ padicValNat 2 (n+1)
    · exact ⟨n,le_rfl,h,Nat.le_add_right ..⟩
    · obtain ⟨i,hi,hh,he⟩ := ih (n+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hend)
      refine ⟨i,by omega,hh,?_⟩
      rw [start_step] at he
      rw [Nat.succ_mul]
      omega

def levelsClock (L H : ℕ) := 2*2^H*(H+L+3)

theorem insert_piece {L : ℕ} (hL : 0<L) (u : Bits) : insert L u ∈ Piece (levelsClock L) := by
  rintro H s hs
  classical
  have hex : ∃ k,live L k=s := by
    by_contra h
    exact hs (by simp [insert,h])
  obtain ⟨k,rfl⟩ := hex
  let n := k/L
  let P := 2^H
  let a := P-n%P
  have hP : 0<P := pow_pos (by decide) _
  have hr := Nat.mod_lt n hP
  have hmul := Nat.div_add_mod n P
  have hpos : 0<a := by dsimp [a]; omega
  have heq : n+(a-1)+1 = P*(n/P+1) := by
    dsimp [a]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hpow : 2^H ∣ n+(a-1)+1 := ⟨n/P+1,heq⟩
  have hrate : H ≤ padicValNat 2 (n+(a-1)+1) :=
    (padicValNat_dvd_iff_le (by omega : n+(a-1)+1 ≠ 0)).mp hpow
  obtain ⟨i,hi,hh,hstart⟩ := seek_long L H n (a-1) hrate
  have hkn : live L k < start L n+L := Nat.add_lt_add_left (Nat.mod_lt k hL) _
  have hn : start L n ≤ live L k := Nat.le_add_right ..
  have hni := (start_strict L).monotone hi
  have hwait : start L i+L - live L k ≤ levelsClock L H := by
    have hd : a-1 ≤ P := by dsimp [a]; omega
    have hmul' := Nat.mul_le_mul_right (L+1+H) hd
    dsimp [levelsClock]
    change _ ≤ 2*P*(H+L+3)
    calc
      _ ≤ P*(L+1+H)+L := by omega
      _ ≤ _ := by nlinarith [Nat.mul_le_mul_right L (show 1 ≤ P from hP)]
  refine ⟨⟨start L i+L-live L k,by omega⟩,fun j => ?_⟩
  change insert L u (live L k+(start L i+L-live L k)+j.val)=0
  apply pad_zero hL u i
  · omega
  · rw [start_step]
    have := j.isLt
    omega

#print axioms start_bound
#print axioms live_strict
#print axioms live_size
#print axioms pad_zero
#print axioms insert_piece

end
end CantorTransfers.Semi
