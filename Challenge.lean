module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# The exact support threshold for prime-power difference readings

An unknown integer vector on 1 through N has at most t nonzero entries,
each of magnitude at most B. For every prime p dividing n, observe the
difference between entries n and n/p modulo the largest power of p dividing n.

When B is positive and N reaches the least common multiple of 1 through 4B,
the first ambiguous support size is the integer quotient N / (2B).
This holds even if N ends partway through a subsequent period.
-/

@[expose] public section

namespace ElasticMathematics.Edges035

/-- Least common multiple of all positive integers through twice D. -/
def universalPeriod (D : ℕ) : ℕ := (Finset.Icc 1 (2*D)).lcm id

end ElasticMathematics.Edges035

namespace ElasticMathematics.FiniteEdges035

/-- The first m entries give zero readings on all observed edges. -/
def EdgesUpTo (m : ℕ) (w : ℕ → ℤ) : Prop :=
  ∀ n p : ℕ, 0<n → n≤m → p.Prime → p∣n →
    ((p ^ n.factorization p : ℕ) : ℤ) ∣ w n - w (n/p)

end ElasticMathematics.FiniteEdges035

namespace ElasticMathematics.Mixed035
variable {ι A : Type*} [Fintype ι]

/-- An integer vector indexed by ι. -/
abbrev Vec (ι : Type*) := ι → ℤ

/-- The indices of all nonzero entries. -/
def support (z : Vec ι) : Finset ι := Finset.univ.filter (fun i => z i ≠ 0)

/-- Each candidate has support at most t and entry magnitudes at most B. -/
def Admissible (t : ℕ) (B : ℤ) (z : Vec ι) : Prop :=
  (support z).card ≤ t ∧ ∀ i, |z i| ≤ B

end ElasticMathematics.Mixed035

namespace ElasticMathematics.Blocks035
open FiniteEdges035

/-- A nonzero difference costs one unit, plus a second if its magnitude exceeds B. -/
def unitCost (B : ℕ) (x : ℤ) : ℕ :=
  (if x≠0 then 1 else 0) + (if (B:ℤ) < |x| then 1 else 0)

/-- Total cost on indices 1 through N. -/
def prefixCost (B N : ℕ) (w : ℕ→ℤ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, unitCost B (w n)

/-- A nonzero prefix with zero readings and magnitude bound 2B. -/
def Eligible (B N : ℕ) (w : ℕ→ℤ) : Prop :=
  EdgesUpTo N w ∧ (∀ n, 0<n → n≤N → |w n|≤2*(B:ℤ)) ∧ (∃ n, 0<n ∧ n≤N ∧ w n≠0)

end ElasticMathematics.Blocks035

namespace ElasticMathematics.Collision035
open Mixed035 Blocks035

/-- The observed indices 1 through N. -/
abbrev Index (N : ℕ) := ↥(Finset.Icc (1:ℕ) N)

/-- Infimum of the costs of eligible differences. -/
noncomputable def C (B N : ℕ) : ℕ :=
  sInf { c | ∃ w, Eligible B N w ∧ prefixCost B N w = c }

/-- Extend an observed vector by zero outside its index set. -/
def pad {N : ℕ} (z : Vec (Index N)) (n : ℕ) : ℤ :=
  if h : n∈Finset.Icc 1 N then z ⟨n,h⟩ else 0

/-- An edge consists of an observed index n and a prime p dividing it. -/
abbrev Edge (N : ℕ) := Σ n : Index N, ↥(n.val.primeFactors)

/-- Each edge is labelled by the least nonnegative residue in its modulus. -/
def syndrome {N : ℕ} (z : Vec (Index N)) (i : Edge N) : ℤ :=
  let n := i.1.val
  let p := i.2.val
  (pad z n - pad z (n/p)) % ((p ^ n.factorization p : ℕ) : ℤ)

/-- Two distinct admissible vectors give identical readings on every edge. -/
def Collision (B N t : ℕ) : Prop :=
  ∃ e f : Vec (Index N), Admissible t (B:ℤ) e ∧ Admissible t (B:ℤ) f ∧
    e ≠ f ∧ syndrome e = syndrome f

end ElasticMathematics.Collision035

namespace ElasticMathematics.Density035
open Edges035 Collision035

/-- The common period bound at amplitude B. -/
def L (B : ℕ) := universalPeriod (2*B)

/-- The radius computed from the minimum cost, using natural-number division. -/
noncomputable def radius (B N : ℕ) := (C B N - 1) / 2

end ElasticMathematics.Density035

namespace ElasticMathematics.Exact035
open Classical Density035 Collision035

/-- The sharp cost, also when N contains an incomplete final period. -/
theorem exact_cost (B N : ℕ) (hp : 0<B) (hN : L B≤N) :
    C B N = 2*(N/(2*B)) := by
  sorry

/-- The resulting radius is one less than the first ambiguous support size. -/
theorem exact_radius (B N : ℕ) (hp : 0<B) (hN : L B≤N) :
    radius B N = N/(2*B)-1 := by
  sorry

/-- A pair of distinct admissible inputs with identical readings exists
exactly when the allowed support reaches the stated threshold. -/
theorem first_collision (B N t : ℕ) (hp : 0<B) (hN : L B≤N) :
    Collision B N t ↔ N/(2*B) ≤ t := by
  sorry

end ElasticMathematics.Exact035
