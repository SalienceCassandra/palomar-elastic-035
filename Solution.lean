module

public import Harmonic
public import Discrepancy

/-!
# Exact threshold for every prefix containing one full period
-/

@[expose] public section

namespace ElasticMathematics.Exact035
open Classical Density035 Collision035 Blocks035 Fourier035
open scoped BigOperators

theorem periodic_lower (B N : ℕ) (hp : 0<B) (hN : L B≤N) [NeZero (L B)]
    (a : ℕ→ℤ) (hb : ∀ x, |periodicGhost (L B) a x| ≤ 2*(B:ℤ))
    (hne : periodicGhost (L B) a ≠ 0) :
    2*(N/(2*B)) ≤ prefixCost B N (fun n => periodicGhost (L B) a n) := by
  by_cases h : 8*(∑ x, |periodicGhost (L B) a x|) < 9*(Fintype.card (ZMod (L B)):ℤ)
  · obtain ⟨c,hc⟩ := Virtual035.periodic_virtual (L B) a
    obtain ⟨hs,ht⟩ := Small035.small _ c hc h
    obtain ⟨H,x,he⟩ := Coset035.spectral_coset _ c hc hne hs ht
    exact CosetPrefix035.lower _ B N hp _ hb H x he
  · rw [ZMod.card] at h
    exact Large035.large B N hp hN a hb (le_of_not_gt h)

theorem prefix_lower (B N : ℕ) (hp : 0<B) (hN : L B ≤ N)
    (w : ℕ→ℤ) (hw : Eligible B N w) :
    2*(N/(2*B)) ≤ prefixCost B N w := by
  let : NeZero (L B) := ⟨(Lpos B).ne'⟩
  obtain ⟨he,hb,n,hn,hN',hnz⟩ := hw
  obtain ⟨a,ha,hbound⟩ := periodic_representation (L B) (2*B) N hN
    (fun d hd hle => cover B d hd (by omega)) w he (by simpa using hb)
  have hne : periodicGhost (L B) a ≠ 0 := by
    intro hz
    apply hnz
    rw [ha n hn hN',hz]
    rfl
  refine (periodic_lower B N hp hN a (by simpa using hbound) hne).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hie⟩ := Finset.mem_Icc.mp hi
  rw [ha i hi hie]

/-- The sharp cost, also when N contains an incomplete final period. -/
theorem exact_cost (B N : ℕ) (hp : 0<B) (hN : L B≤N) :
    C B N = 2*(N/(2*B)) := by
  have hL := Lpos B
  obtain ⟨w,hw,hc⟩ := C_attained B N hp (hL.trans_le hN)
  have h2 := (Nat.le_of_dvd hL (cover B (2*B) (by omega) (by omega))).trans hN
  exact le_antisymm (Bridge035.heavy_upper B N hp h2)
    ((prefix_lower B N hp hN w hw).trans_eq hc)

theorem exact_radius (B N : ℕ) (hp : 0<B) (hN : L B≤N) :
    radius B N = N/(2*B)-1 := by
  rw [radius,exact_cost _ _ hp hN]
  omega

theorem first_collision (B N t : ℕ) (hp : 0<B) (hN : L B≤N) :
    Collision B N t ↔ N/(2*B) ≤ t := by
  rw [finite_collision_iff _ _ _ hp ((Lpos B).trans_le hN),exact_cost _ _ hp hN]
  omega

end ElasticMathematics.Exact035
