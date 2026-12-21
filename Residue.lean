module

public import Mathlib.Tactic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.QuotientGroup

/-!
# Divisor congruences and differences of bounded vectors
-/

@[expose] public section

namespace ElasticMathematics.Checkpoint035
open scoped BigOperators

def ghost (a : ℕ → ℤ) (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) * a d

/-- Two integers in the amplitude window cannot differ by a nonzero multiple
of a modulus larger than twice the amplitude. -/
theorem unique_bounded_residue (D m x y : ℤ) (hm : 2*D < m)
    (hx : |x| ≤ D) (hy : |y| ≤ D) (hd : m ∣ x-y) :
    x = y := by
  obtain ⟨c,hc⟩ := hd
  have hD : 0 ≤ D := (abs_nonneg x).trans hx
  have hm0 : 0 < m := by omega
  by_contra hne
  have hcn : c ≠ 0 := by
    intro h0
    rw [h0,mul_zero,sub_eq_zero] at hc
    exact hne hc
  have hc1 : 1 ≤ |c| := by
    rcases abs_cases c with ⟨hh,hh'⟩ | ⟨hh,hh'⟩ <;> omega
  have hb : |x-y| ≤ 2*D := by
    have ht := abs_sub x y
    omega
  rw [hc, abs_mul, abs_of_pos hm0] at hb
  have hp := mul_le_mul_of_nonneg_left hc1 hm0.le
  rw [mul_one] at hp
  omega

def delta (d : ℕ) (v : ℤ) : ℕ → ℤ := fun i => if i=d then v else 0

theorem ghost_delta (d : ℕ) (v : ℤ) (n : ℕ) (hn : 0<n) :
    ghost (delta d v) n = if d ∣ n then (d:ℤ)*v else 0 := by
  classical
  unfold ghost delta
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
  simp [Nat.mem_divisors, hn.ne']

theorem ghost_add (a b : ℕ → ℤ) (n : ℕ) :
    ghost (a+b) n = ghost a n + ghost b n := by
  unfold ghost
  simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]

end ElasticMathematics.Checkpoint035

/-! Integral prime-power edge congruences, constructive inversion, and period rigidity. -/
namespace ElasticMathematics.Edges035
open Checkpoint035
open scoped BigOperators

def Edges (w : ℕ → ℤ) : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → p ∣ n →
    ((p ^ n.factorization p : ℕ) : ℤ) ∣ w n - w (n/p)

theorem edge_divisor (n p d : ℕ) (hn : 0<n) (hp : p.Prime) (hpn : p∣n)
    (hd : d∣n) (hnd : ¬ d∣n/p) : p ^ n.factorization p ∣ d := by
  have hn' : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hd' : 0<d := Nat.pos_of_dvd_of_pos hd hn
  have hle := (Nat.factorization_le_iff_dvd hd'.ne' hn.ne').mpr hd
  apply (hp.pow_dvd_iff_le_factorization hd'.ne').mpr
  by_contra! h
  apply hnd
  apply (Nat.factorization_prime_le_iff_dvd hd'.ne' hn'.ne').mp
  intro q hq
  rw [Nat.factorization_div hpn, Finsupp.tsub_apply]
  by_cases hqp : q=p
  · subst q
    rw [hp.factorization_self]
    omega
  · rw [hp.factorization, Finsupp.single_apply, ite_eq_right hqp, tsub_zero]
    exact hle q

theorem ghost_edges (a : ℕ → ℤ) : Edges (ghost a) := by
  intro n p hn hp hpn
  have hn' : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn hpn) hp.pos
  have hs : (n/p).divisors ⊆ n.divisors :=
    Nat.divisors_subset_of_dvd hn.ne' (Nat.div_dvd_of_dvd hpn)
  unfold ghost
  rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro d hd
  have hh := Finset.mem_sdiff.mp hd
  have hdn := (Nat.mem_divisors.mp hh.1).1
  have hnd : ¬ d∣n/p := fun h => hh.2 (Nat.mem_divisors.mpr ⟨h,hn'.ne'⟩)
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr
    (edge_divisor n p d hn hp hpn hdn hnd)) _

/-- A completely constructive triangular inversion, extending one coordinate at a time. -/
def approximate (w : ℕ → ℤ) : ℕ → (ℕ → ℤ)
  | 0 => 0
  | n+1 => approximate w n + delta (n+1)
      ((w (n+1) - ghost (approximate w n) (n+1)) / (n+1))

def universalPeriod (D : ℕ) : ℕ := (Finset.Icc 1 (2*D)).lcm id

theorem universalPeriod_pos (D : ℕ) : 0 < universalPeriod D := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [universalPeriod, Finset.lcm_eq_zero_iff] at h
  simp at h

theorem divides_universalPeriod (D d : ℕ) (hd : 0<d) (hle : d≤2*D) :
    d ∣ universalPeriod D :=
  Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hd,hle⟩)

end ElasticMathematics.Edges035

namespace ElasticMathematics.FiniteEdges035
open Checkpoint035 Edges035

def EdgesUpTo (m : ℕ) (w : ℕ → ℤ) : Prop :=
  ∀ n p : ℕ, 0<n → n≤m → p.Prime → p∣n →
    ((p ^ n.factorization p : ℕ) : ℤ) ∣ w n - w (n/p)

theorem local_residue (w : ℕ → ℤ) (a : ℕ → ℤ)
    (n : ℕ) (hn : 0<n)
    (hw : ∀ p, p.Prime → p∣n → ((p ^ n.factorization p : ℕ) : ℤ) ∣ w n - w (n/p)) (hprev : ∀ k, 0<k → k<n → ghost a k = w k) :
    (n : ℤ) ∣ w n - ghost a n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  have hk := (hp.pow_dvd_iff_le_factorization hn.ne').mp hpk
  by_cases hk0 : k=0
  · simp [hk0]
  have hpdiv : p∣n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  have hpos := Nat.div_pos (Nat.le_of_dvd hn hpdiv) hp.pos
  have hlt := Nat.div_lt_self hn hp.one_lt
  have hw' := hw p hp hpdiv
  have ha := ghost_edges a n p hn hp hpdiv
  rw [hprev _ hpos hlt] at ha
  have hcomb := dvd_sub hw' ha
  have he : (w n - w (n/p)) - (ghost a n - w (n/p)) = w n - ghost a n := by ring
  rw [he, Int.natCast_dvd] at hcomb
  exact dvd_trans ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mpr hk) hcomb

theorem finite_prefix (w : ℕ → ℤ) (m : ℕ) (hw : EdgesUpTo m w) :
    ∀ n, 0<n → n≤m → ghost (approximate w m) n = w n := by
  induction m with
  | zero => intro n hn hnm; omega
  | succ m ih =>
    have hp : EdgesUpTo m w := fun n p hn hle hp hd => hw n p hn (by omega) hp hd
    intro n hn hnm
    rw [approximate, ghost_add, ghost_delta _ _ _ hn]
    by_cases he : n=m+1
    · subst n
      simp only [dvd_refl, ite_true]
      have hd := local_residue w (approximate w m) (m+1) (by omega) (fun p hp' hd => hw _ p (by omega) le_rfl hp' hd)
        (fun k hk hkm => ih hp k hk (by omega))
      have ht := Int.ediv_mul_cancel hd
      push_cast at ht ⊢
      linarith
    · have hlt : n<m+1 := by omega
      have hnd : ¬ m+1∣n := fun hd => by have := Nat.le_of_dvd hn hd; omega
      simp [hnd, ih hp n hn (by omega)]


theorem finite_edges_iff_expansion (m : ℕ) (w : ℕ → ℤ) :
    EdgesUpTo m w ↔ ∃ a : ℕ → ℤ, ∀ n, 0<n → n≤m → ghost a n=w n := by
  constructor
  · intro hw
    exact ⟨approximate w m, finite_prefix w m hw⟩
  · rintro ⟨a,ha⟩ n p hn hnm hp hd
    have hpos := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hle := Nat.div_le_self n p
    rw [← ha n hn hnm, ← ha (n/p) hpos (hle.trans hnm)]
    exact ghost_edges a n p hn hp hd

theorem finite_gcd_rigidity (D L m : ℕ) (hL : 0<L)
    (hcover : ∀ d, 0<d → d≤2*D → d∣L)
    (w : ℕ → ℤ) (hw : EdgesUpTo m w) (hb : ∀ n, 0<n → n≤m → |w n|≤(D:ℤ)) :
    ∀ n, 0<n → n≤m → w n = w (n.gcd L) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn hnm
    by_cases hd : n∣L
    · rw [Nat.gcd_eq_left hd]
    · have hbad : ∃ p, p.Prime ∧ L.factorization p < n.factorization p := by
        by_contra! h
        exact hd ((Nat.factorization_prime_le_iff_dvd hn.ne' hL.ne').mp h)
      obtain ⟨p,hp,hbad⟩ := hbad
      have hpdiv : p∣n := (hp.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
      have hpos := Nat.div_pos (Nat.le_of_dvd hn hpdiv) hp.pos
      have hlt := Nat.div_lt_self hn hp.one_lt
      have hbig : 2*D < p^n.factorization p := by
        by_contra! h
        exact (not_le_of_gt hbad) ((hp.pow_dvd_iff_le_factorization hL.ne').mp
          (hcover _ (pow_pos hp.pos _) h))
      have hsame : w n = w (n/p) :=
        unique_bounded_residue (D:ℤ) _ _ _ (by exact_mod_cast hbig)
          (hb n hn hnm) (hb _ hpos (by omega)) (hw n p hn hnm hp hpdiv)
      have hg : (n/p).gcd L = n.gcd L := by
        have h1 : (n/p).gcd L ≠ 0 := by simp [hpos.ne']
        have h2 : n.gcd L ≠ 0 := by simp [hn.ne']
        apply (Nat.factorization_inj h1 h2)
        rw [Nat.factorization_gcd hpos.ne' hL.ne', Nat.factorization_gcd hn.ne' hL.ne',
          Nat.factorization_div hpdiv]
        ext q
        simp only [Finsupp.inf_apply, Finsupp.tsub_apply]
        by_cases hq : q=p
        · subst q
          rw [hp.factorization_self]
          omega
        · rw [hp.factorization, Finsupp.single_apply, ite_eq_right hq, tsub_zero]
      rw [hsame, ih _ hlt hpos (by omega), hg]

end ElasticMathematics.FiniteEdges035

/-! The exact mixed-support difference criterion of checkpoint 035.
No property of the observation map is needed except additivity. -/
namespace ElasticMathematics.Mixed035
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
abbrev Vec (ι : Type*) := ι → ℤ

def support (z : Vec ι) : Finset ι := Finset.univ.filter (fun i => z i ≠ 0)
def large (B : ℤ) (z : Vec ι) : Finset ι := Finset.univ.filter (fun i => B < |z i|)

omit [DecidableEq ι] in
@[simp] theorem mem_support (z : Vec ι) (i : ι) : i ∈ support z ↔ z i ≠ 0 := by
  simp [support]
omit [DecidableEq ι] in
@[simp] theorem mem_large (B : ℤ) (z : Vec ι) (i : ι) : i ∈ large B z ↔ B < |z i| := by
  simp [large]

def Admissible (t : ℕ) (B : ℤ) (z : Vec ι) : Prop :=
  (support z).card ≤ t ∧ ∀ i, |z i| ≤ B

def DifferenceAdmissible (t : ℕ) (B : ℤ) (z : Vec ι) : Prop :=
  (support z).card + (large B z).card ≤ 2*t ∧ ∀ i, |z i| ≤ 2*B

theorem mixed_necessary (t : ℕ) (B : ℤ) (e f : Vec ι)
    (he : Admissible t B e) (hf : Admissible t B f) :
    DifferenceAdmissible t B (e-f) := by
  have hs : support (e-f) ⊆ support e ∪ support f := by
    intro i hi
    simp only [mem_support, Pi.sub_apply, Finset.mem_union] at hi ⊢
    by_contra! h
    exact hi (by rw [h.1,h.2,sub_self])
  have hl : large B (e-f) ⊆ support e ∩ support f := by
    intro i hi
    simp only [mem_large, Pi.sub_apply, Finset.mem_inter, mem_support] at hi ⊢
    have he' := he.2 i
    have hf' := hf.2 i
    constructor
    · intro h
      rw [h,zero_sub,abs_neg] at hi
      omega
    · intro h
      rw [h,sub_zero] at hi
      omega
  have hc := Finset.card_union_add_card_inter (support e) (support f)
  have h1 := Finset.card_le_card hs
  have h2 := Finset.card_le_card hl
  refine ⟨?_,?_⟩
  · have he' := he.1
    have hf' := hf.1
    omega
  · intro i
    change |e i - f i| ≤ 2*B
    have h := abs_sub (e i) (f i)
    have h1 := he.2 i
    have h2 := hf.2 i
    omega

/-- Construct the two bounded errors from an allowable signed difference.
The large coordinates occupy both supports; small ones are partitioned. -/
theorem mixed_sufficient (t : ℕ) (B : ℤ) (hB : 0 ≤ B) (z : Vec ι)
    (hz : DifferenceAdmissible t B z) :
    ∃ e f : Vec ι, Admissible t B e ∧ Admissible t B f ∧ z = e-f := by
  let L := large B z
  let S := support z \ L
  have hL : L ⊆ support z := by
    intro i hi
    change i ∈ large B z at hi
    rw [mem_large] at hi
    rw [mem_support]
    intro h
    simp [h] at hi
    omega
  have hcard := Finset.card_sdiff_add_card_eq_card hL
  change S.card + L.card = (support z).card at hcard
  have hc := hz.1
  change (support z).card + L.card ≤ 2*t at hc
  have hLt : L.card ≤ t := by omega
  let k := min S.card (t-L.card)
  obtain ⟨T,hT,hTk⟩ := Finset.exists_subset_card_eq (s := S) (n := k) (min_le_left _ _)
  have hTk' : T.card ≤ t-L.card := by rw [hTk]; exact min_le_right _ _
  have hRest : (S \ T).card ≤ t-L.card := by
    have hh := Finset.card_sdiff_add_card_eq_card hT
    dsimp [k] at hTk
    omega
  let e : Vec ι := fun i =>
    if i ∈ L then (if 0 ≤ z i then B else -B) else
    if i ∈ T then z i else 0
  let f : Vec ι := fun i => e i-z i
  have heS : support e ⊆ L ∪ T := by
    intro i hi
    rw [mem_support] at hi
    rw [Finset.mem_union]
    by_contra! h
    exact hi (by simp [e,h.1,h.2])
  have hfS : support f ⊆ L ∪ (S \ T) := by
    intro i hi
    rw [mem_support] at hi
    rw [Finset.mem_union]
    by_contra! h
    have hnot := h.2
    by_cases hiT : i ∈ T
    · exact hi (by simp [f,e,h.1,hiT])
    · have hiS : i ∉ S := by
        intro hs
        exact hnot (Finset.mem_sdiff.mpr ⟨hs,hiT⟩)
      have hi0 : z i = 0 := by
        by_contra hne
        exact hiS (Finset.mem_sdiff.mpr ⟨(mem_support z i).mpr hne,h.1⟩)
      exact hi (by simp [f,e,h.1,hiT,hi0])
  have heC : (support e).card ≤ t := by
    have h1 := Finset.card_le_card heS
    have h2 := Finset.card_union_le L T
    omega
  have hfC : (support f).card ≤ t := by
    have h1 := Finset.card_le_card hfS
    have h2 := Finset.card_union_le L (S \ T)
    omega
  have hbounds (i : ι) : |e i| ≤ B ∧ |f i| ≤ B := by
    have hzi := abs_le.mp (hz.2 i)
    by_cases hiL : i ∈ L
    · have hll : B < |z i| := (mem_large B z i).mp hiL
      by_cases hsign : 0 ≤ z i
      · rw [abs_of_nonneg hsign] at hll
        simp only [e, f, hiL, ite_true, hsign]
        exact ⟨by rw [abs_of_nonneg hB], abs_le.mpr (by omega)⟩
      · have hn : z i < 0 := by omega
        rw [abs_of_neg hn] at hll
        simp only [e, f, hiL, ite_true, hsign, ite_false]
        exact ⟨by rw [abs_neg,abs_of_nonneg hB], abs_le.mpr (by omega)⟩
    · have hll : |z i| ≤ B := by
        apply le_of_not_gt
        exact fun ha => hiL ((mem_large B z i).mpr ha)
      by_cases hiT : i ∈ T
      · simp [e,f,hiL,hiT,hll,hB]
      · simp [e,f,hiL,hiT,hll,hB]
  refine ⟨e,f,⟨heC,fun i => (hbounds i).1⟩,⟨hfC,fun i => (hbounds i).2⟩,?_⟩
  funext i
  change z i = e i - (e i-z i)
  omega

end ElasticMathematics.Mixed035

namespace ElasticMathematics.Fourier035
open scoped BigOperators
open ZMod AddChar Classical
variable (L : ℕ) [NeZero L]

noncomputable def virtualChar {ι : Type*} [Fintype ι]
    (H : ι → AddSubgroup (ZMod L)) (a : ι → ℤ) (x : ZMod L) : ℤ :=
  ∑ i, if x∈H i then ((H i).index : ℤ) * a i else 0

/-- Canonical subgroup of residues divisible by a divisor of the period. -/
def divisorSubgroup (d : ℕ) (h : d∣L) : AddSubgroup (ZMod L) :=
  (ZMod.castHom h (ZMod d)).toAddMonoidHom.ker

theorem mem_divisorSubgroup (d : ℕ) (h : d∣L) (x : ZMod L) :
    x ∈ divisorSubgroup L d h ↔ d∣x.val := by
  change ZMod.castHom h (ZMod d) x = 0 ↔ _
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

theorem divisorSubgroup_index (d : ℕ) (h : d∣L) :
    (divisorSubgroup L d h).index = d := by
  have hd : d≠0 := (Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero (NeZero.ne L))).ne'
  let : NeZero d := ⟨hd⟩
  let f := (ZMod.castHom h (ZMod d)).toAddMonoidHom
  have hs : Function.Surjective f := by
    intro x
    refine ⟨(x.val : ZMod L), ?_⟩
    change ZMod.castHom h (ZMod d) (x.val : ZMod L) = x
    rw [map_natCast, ZMod.natCast_zmod_val]
  change f.ker.index = d
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hs]
  simp

/-- The divisor expansion on one cyclic period is a virtual character. -/
noncomputable def periodicGhost (a : ℕ→ℤ) (x : ZMod L) : ℤ :=
  ∑ d ∈ L.divisors, if d∣x.val then (d:ℤ)*a d else 0

theorem periodicGhost_eq_virtual (a : ℕ→ℤ) :
    periodicGhost L a = virtualChar L
      (fun d : {d // d∈L.divisors} => divisorSubgroup L d (Nat.dvd_of_mem_divisors d.2))
      (fun d => a d) := by
  classical
  funext x
  unfold periodicGhost virtualChar
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro d _
  rw [mem_divisorSubgroup, divisorSubgroup_index]
  split_ifs <;> rfl

end ElasticMathematics.Fourier035

namespace ElasticMathematics.Threshold035
open scoped BigOperators
open ElasticMathematics.Fourier035 ElasticMathematics.Mixed035
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cost (B : ℤ) (z : ι→ℤ) : ℕ := (support z).card + (large B z).card

omit [DecidableEq ι] in
theorem abs_le_cost (B : ℤ) (hB : 0≤B) (z : ι→ℤ)
    (hb : ∀ i, |z i|≤2*B) :
    (∑ i, |z i|) ≤ B * (cost B z : ℤ) := by
  classical
  have h1 : ∀ i, |z i|≤B*((if z i≠0 then 1 else 0)+(if B < |z i| then 1 else 0)) := by
    intro i
    have hi := hb i
    by_cases hz : z i=0
    · simp [hz,not_lt_of_ge hB]
    · by_cases hlarge : B < |z i|
      · simp [hz,hlarge]; linarith
      · simp [hz,hlarge]; omega
  have he := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => h1 i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at he
  unfold cost support large
  push_cast
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter,Finset.sum_filter]
  exact he

end ElasticMathematics.Threshold035

namespace ElasticMathematics.PeriodBridge035
open Checkpoint035 Edges035 FiniteEdges035 Fourier035 Mixed035 Threshold035
variable (L : ℕ) [NeZero L]

theorem ghost_gcd (a : ℕ → ℤ) (n : ℕ) :
    ghost a (n.gcd L) = ∑ d ∈ L.divisors, if d∣n then (d:ℤ)*a d else 0 := by
  classical
  unfold ghost
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter]
  have hL : L≠0 := NeZero.ne L
  have hg : n.gcd L≠0 := by simp [hL]
  simp [hL,hg,Nat.dvd_gcd_iff,and_comm]

end ElasticMathematics.PeriodBridge035

/-! Sharp weight bounds on any prefix of at least one full period. -/
namespace ElasticMathematics.Blocks035
open Checkpoint035 Edges035 FiniteEdges035 Fourier035 Mixed035 Threshold035 PeriodBridge035

def unitCost (B : ℕ) (x : ℤ) : ℕ :=
  (if x≠0 then 1 else 0) + (if (B:ℤ) < |x| then 1 else 0)

def prefixCost (B N : ℕ) (w : ℕ→ℤ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, unitCost B (w n)

def Eligible (B N : ℕ) (w : ℕ→ℤ) : Prop :=
  EdgesUpTo N w ∧ (∀ n, 0<n → n≤N → |w n|≤2*(B:ℤ)) ∧ (∃ n, 0<n ∧ n≤N ∧ w n≠0)

theorem cost_unit_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (B : ℕ) (z : ι→ℤ) :
    cost (B:ℤ) z = ∑ i, unitCost B (z i) := by
  unfold cost support large unitCost
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,Finset.sum_filter, Finset.sum_filter,
    Finset.sum_add_distrib]

theorem prefix_range (B N : ℕ) (w : ℕ→ℤ) :
    prefixCost B N w = ∑ i ∈ Finset.range N, unitCost B (w (i+1)) := by
  symm
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi
    simp only [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i hi j hj e
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rfl

section
variable (L : ℕ) [NeZero L]

theorem cycle_sum (f : ZMod L → ℕ) :
    (∑ i ∈ Finset.range L, f ((i:ZMod L)+1)) = ∑ x, f x := by
  apply Finset.sum_bij (fun (i : ℕ) _ => (i:ZMod L)+1)
  · intro i _
    exact Finset.mem_univ _
  · intro i hi j hj h
    have he := congrArg ZMod.val (add_right_cancel h)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using he
  · intro x _
    refine ⟨(x-1).val, Finset.mem_range.mpr (ZMod.val_lt _),?_⟩
    simp
  · intro i _
    rfl

theorem ghost_periodicValue (a : ℕ → ℤ) (n : ℕ) :
    periodicGhost L a (n:ZMod L) = ghost a (n.gcd L) := by
  rw [ghost_gcd L a n]
  unfold periodicGhost
  apply Finset.sum_congr rfl
  intro d hd
  simp only [ZMod.val_natCast,Nat.dvd_mod_iff (Nat.dvd_of_mem_divisors hd)]

/-- All bounded entries, including the tail of a prefix, match a single
periodic ghost, whose full period is bounded. -/
theorem periodic_representation (D N : ℕ) (hLN : L≤N)
    (hcover : ∀ d, 0<d → d≤2*D → d∣L)
    (w : ℕ→ℤ) (he : EdgesUpTo N w) (hb : ∀ n, 0<n → n≤N → |w n|≤(D:ℤ)) :
    ∃ a : ℕ→ℤ, (∀ n, 0<n → n≤N → w n = periodicGhost L a n) ∧
      (∀ x, |periodicGhost L a x|≤(D:ℤ)) := by
  have hL : 0<L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨a,ha⟩ := (finite_edges_iff_expansion N w).mp he
  have hg (n : ℕ) : periodicGhost L a (n:ZMod L) = w (n.gcd L) := by
    rw [ghost_periodicValue,ha _ (Nat.gcd_pos_of_pos_right _ hL)
      ((Nat.le_of_dvd hL (Nat.gcd_dvd_right _ _)).trans hLN)]
  refine ⟨a,?_,?_⟩
  · intro n hn hN
    rw [hg]
    exact finite_gcd_rigidity D L N hL hcover w he hb n hn hN
  · intro x
    have h := hg x.val
    rw [ZMod.natCast_zmod_val] at h
    rw [h]
    exact hb _ (Nat.gcd_pos_of_pos_right _ hL)
      ((Nat.le_of_dvd hL (Nat.gcd_dvd_right _ _)).trans hLN)

end

end ElasticMathematics.Blocks035

/-! Exact mixed-cost minimum, observed edge syndromes and finite radii. -/
namespace ElasticMathematics.Collision035
open Checkpoint035 Edges035 FiniteEdges035 Mixed035 Blocks035

abbrev Index (N : ℕ) := ↥(Finset.Icc (1:ℕ) N)

noncomputable def C (B N : ℕ) : ℕ :=
  sInf { c | ∃ w, Eligible B N w ∧ prefixCost B N w = c }

theorem C_attained (B N : ℕ) (hB : 0<B) (hN : 0<N) :
    ∃ w, Eligible B N w ∧ prefixCost B N w = C B N := by
  let w : ℕ→ℤ := fun _ => 1
  have he : Eligible B N w := by
    refine ⟨?_,?_,1,by omega,hN,one_ne_zero⟩
    · intro n p hn hnN hp hd
      simp [w]
    · intro n hn hnN
      simp [w]
      omega
  exact Nat.sInf_mem (s := {c | ∃ u, Eligible B N u ∧ prefixCost B N u = c})
    ⟨_,w,he,rfl⟩

theorem C_le (B N : ℕ) (w : ℕ→ℤ) (hw : Eligible B N w) :
    C B N ≤ prefixCost B N w :=
  Nat.sInf_le (s := {c | ∃ u, Eligible B N u ∧ prefixCost B N u = c}) ⟨w,hw,rfl⟩

def cut (N : ℕ) (w : ℕ→ℤ) : Vec (Index N) := fun i => w i.1

def pad {N : ℕ} (z : Vec (Index N)) (n : ℕ) : ℤ :=
  if h : n∈Finset.Icc 1 N then z ⟨n,h⟩ else 0

@[simp] theorem cut_pad {N : ℕ} (z : Vec (Index N)) : cut N (pad z) = z := by
  funext i
  simp [cut,pad,i.2]

theorem cost_eq (B N : ℕ) (w : ℕ→ℤ) :
    prefixCost B N w = (support (cut N w)).card + (large (B:ℤ) (cut N w)).card := by
  rw [prefixCost,Finset.sum_subtype (F := (inferInstance : Fintype (Index N))) (p := fun n => n∈Finset.Icc 1 N) _ (fun _ => Iff.rfl)]
  change _ = Threshold035.cost (B:ℤ) (cut N w)
  rw [cost_unit_sum]
  rfl

abbrev Edge (N : ℕ) := Σ n : Index N, ↥(n.val.primeFactors)

/-- Each edge is labelled by the least nonnegative residue in its modulus. -/
def syndrome {N : ℕ} (z : Vec (Index N)) (i : Edge N) : ℤ :=
  let n := i.1.val
  let p := i.2.val
  (pad z n - pad z (n/p)) % ((p ^ n.factorization p : ℕ) : ℤ)

theorem syndrome_eq_iff {N : ℕ} (e f : Vec (Index N)) (w : ℕ→ℤ)
    (hcut : cut N w = e-f) : syndrome e = syndrome f ↔ EdgesUpTo N w := by
  have split_edge (n p : ℕ) (hn : 0<n) (hle : n≤N) (hp : p.Prime) (hd : p∣n) :
      syndrome e ⟨⟨n,Finset.mem_Icc.mpr ⟨hn,hle⟩⟩,⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩⟩⟩ =
      syndrome f ⟨⟨n,Finset.mem_Icc.mpr ⟨hn,hle⟩⟩,⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩⟩⟩ ↔
      ((p ^ n.factorization p : ℕ) : ℤ) ∣ w n - w (n/p) := by
    have hh (a : ℕ) (ha : 0<a) (haN : a≤N) : w a = pad e a - pad f a := by
      have hm : a ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨ha,haN⟩
      simpa only [cut,pad,dite_eq_left hm,Pi.sub_apply] using congrFun hcut ⟨a,hm⟩
    have hdiv := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hsmall := (Nat.div_le_self n p).trans hle
    dsimp only [syndrome]
    rw [hh n hn hle,hh (n/p) hdiv hsmall,Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← Int.dvd_iff_emod_eq_zero]
    rw [sub_sub_sub_comm]
  constructor
  · intro h n p hn hle hp hd
    exact (split_edge n p hn hle hp hd).mp (congrFun h _)
  · intro h
    funext i
    obtain ⟨⟨n,hn⟩,⟨p,hp⟩⟩ := i
    obtain ⟨hn,hle⟩ := Finset.mem_Icc.mp hn
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact (split_edge n p hn hle hp hd).mpr (h n p hn hle hp hd)

def Collision (B N t : ℕ) : Prop :=
  ∃ e f : Vec (Index N), Admissible t (B:ℤ) e ∧ Admissible t (B:ℤ) f ∧
    e ≠ f ∧ syndrome e = syndrome f

theorem finite_collision_iff (B N t : ℕ) (hB : 0<B) (hN : 0<N) :
    Collision B N t ↔ C B N ≤ 2*t := by
  constructor
  · rintro ⟨e,f,he,hf,hne,hsy⟩
    let w := pad (e-f)
    have hw : cut N w = e-f := cut_pad _
    have hm := mixed_necessary t (B:ℤ) e f he hf
    rw [← hw] at hm
    have hE : Eligible B N w := by
      refine ⟨(syndrome_eq_iff e f w hw).mp hsy,?_,?_⟩
      · intro n hn hle
        exact hm.2 ⟨n,Finset.mem_Icc.mpr ⟨hn,hle⟩⟩
      · by_contra! hz
        apply sub_ne_zero.mpr hne
        rw [← hw]
        funext i
        exact hz i.val (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2
    apply (C_le B N w hE).trans
    rw [cost_eq]
    exact hm.1
  · intro ht
    obtain ⟨w,⟨hw,hb,⟨n,hn,hle,hnz⟩⟩,hc⟩ := C_attained B N hB hN
    have hm : DifferenceAdmissible t (B:ℤ) (cut N w) := by
      rw [cost_eq] at hc
      exact ⟨hc.le.trans ht, fun i => hb i.val (Finset.mem_Icc.mp i.2).1 (Finset.mem_Icc.mp i.2).2⟩
    obtain ⟨e,f,he,hf,hcut⟩ := mixed_sufficient t (B:ℤ) (by omega) _ hm
    refine ⟨e,f,he,hf,?_,(syndrome_eq_iff e f w hcut).mpr hw⟩
    intro h
    rw [h,sub_self] at hcut
    exact hnz (congrFun hcut ⟨n,Finset.mem_Icc.mpr ⟨hn,hle⟩⟩)

end ElasticMathematics.Collision035

namespace ElasticMathematics.Density035
open Edges035 Blocks035 Collision035

def L (B : ℕ) := universalPeriod (2*B)
noncomputable def radius (B N : ℕ) := (C B N - 1) / 2

theorem Lpos (B : ℕ) : 0<L B := universalPeriod_pos _
theorem cover (B d : ℕ) (hd : 0<d) (hle : d≤4*B) : d∣L B :=
  divides_universalPeriod (2*B) d hd (by omega)

end ElasticMathematics.Density035

namespace ElasticMathematics.Bridge035
open Checkpoint035 Edges035 FiniteEdges035 Blocks035 Collision035 Fourier035
open scoped BigOperators

theorem heavy_prefix (B N : ℕ) (hp : 0<B) :
    prefixCost B N (ghost (delta (2*B) 1)) = 2*(N/(2*B)) := by
  rw [prefix_range]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_div, ghost_delta _ _ _ (by omega)]
    split_ifs with h <;> simp [unitCost,hp.ne',abs_of_nonneg (show 0 ≤ 2*(B:ℤ) by omega)]
    split_ifs <;> omega

theorem heavy_upper (B N : ℕ) (hp : 0<B) (hN : 2*B ≤ N) :
    C B N ≤ 2*(N/(2*B)) := by
  rw [←heavy_prefix B N hp]
  refine C_le B N _ ⟨?_,?_,2*B,by omega,hN,?_⟩
  · intro n p hn _ hpr hd
    exact ghost_edges _ n p hn hpr hd
  · intro n hn _
    rw [ghost_delta _ _ _ hn]
    split_ifs <;> simp [abs_of_nonneg (show 0 ≤ 2*(B:ℤ) by omega)]
  · rw [ghost_delta _ _ _ (by omega)]
    simp [hp.ne']

end ElasticMathematics.Bridge035
