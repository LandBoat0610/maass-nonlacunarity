/-
  Finite coefficient certificate for the positive kernel in the Maass note.
  Lean 4, core only.  No analytic facts about L-functions are imported.

  Put z = exp(2 i theta) and D_m(z) = 1 + ... + z^(m-1).  A symmetric
  Laurent polynomial is specified by its coefficients at z^k for k >= 0.
  In D_m(z)D_m(z^(-1)), the coefficient counts pairs (j+k,j) with
  0 <= j < m and j+k < m.  In the alternating product its sign is (-1)^k.
  U_(2r)(cos theta) = sum_{-r <= k <= r} z^k.

  We check equality of all the integer coefficients *before* dividing
  by m^2, the support on U_(4j), positivity and the coefficient bound.
  Run: lean Fejer4.lean
-/
import Init

namespace MaassKernel

/-- Count the pairs by incrementing the upper endpoint of the index range. -/
def pairs (k : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => pairs k m + (if k ≤ m then 1 else 0)

theorem pair_count (k m : Nat) : pairs k m = m - k := by
  induction m with
  | zero => simp [pairs]
  | succ m ih =>
    rw [pairs, ih]
    split <;> omega

def tri (m k : Nat) : Int := (pairs k m : Int)

theorem tri_eq (m k : Nat) : tri m k = ((m - k : Nat) : Int) := by
  simp [tri, pair_count]

/-- Sum of the coefficients of |D_a|² over 0 ≤ a < m. -/
def prefixSum (k : Nat) : Nat → Int
  | 0 => 0
  | m+1 => prefixSum k m + tri m k

theorem prefix_diff (m k : Nat) :
    prefixSum k m - prefixSum (k+1) m = tri m (k+1) := by
  induction m with
  | zero => simp [prefixSum, tri_eq]
  | succ m ih =>
    simp only [prefixSum, tri_eq] at ih ⊢
    omega

theorem prefix_vanish {m k : Nat} (h : m ≤ k) : prefixSum k m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [prefixSum, ih (by omega), tri_eq]
    omega

/-- Coefficient of |D_m(-z)|² + |D_m(z)|² + 2 sum_{0 ≤ a < m} |D_a(z)|². -/
def lhs (m k : Nat) : Int :=
  (if k % 2 = 0 then tri m k else -tri m k) + tri m k + 2 * prefixSum k m

/-- Coefficient at U_(2r) on the character side, including zero odd modes. -/
def weight (m r : Nat) : Int :=
  if r < m ∧ r % 2 = 0 then 2 * (2 * (m : Int) - 2 * (r : Int) - 1) else 0

theorem weight_range (m r : Nat) :
    0 ≤ weight m r ∧ weight m r ≤ 4 * (m : Int) := by
  unfold weight
  split <;> omega

theorem weight_odd (m j : Nat) : weight m (2*j+1) = 0 := by
  unfold weight
  split <;> omega

theorem weight_even (m j : Nat) (h : 2*j < m) :
    weight m (2*j) = 2 * (2 * (m : Int) - 4 * (j : Int) - 1) := by
  unfold weight
  split <;> omega

theorem consecutive (m k : Nat) : lhs m k - lhs m (k+1) = weight m k := by
  have hp := prefix_diff m k
  unfold lhs weight
  simp only [tri_eq] at hp ⊢
  split <;> split <;> split <;> omega

theorem lhs_vanish {m k : Nat} (h : m ≤ k) : lhs m k = 0 := by
  unfold lhs
  simp only [tri_eq, prefix_vanish h]
  split <;> omega

/-- Since U_(2r) contains z^k exactly for r ≥ k, add weights from k on. -/
def suffix (m k : Nat) : Nat → Int
  | 0 => 0
  | n+1 => suffix m k n + weight m (k+n)

theorem telescope (m k n : Nat) :
    suffix m k n = lhs m k - lhs m (k+n) := by
  induction n with
  | zero => simp [suffix]
  | succ n ih =>
    rw [suffix, ih]
    change lhs m k - lhs m (k + n) + weight m (k + n) =
      lhs m k - lhs m (k + n + 1)
    have h := consecutive m (k+n)
    omega

/-- The polynomial identity holds in every mode, also m = 0 before scaling. -/
theorem kernel_coefficients (m k : Nat) : lhs m k = suffix m k (m-k) := by
  rw [telescope, lhs_vanish (show m ≤ k + (m-k) by omega), Int.sub_zero]

end MaassKernel

#print axioms MaassKernel.kernel_coefficients
#print axioms MaassKernel.weight_range
#print axioms MaassKernel.weight_odd
#print axioms MaassKernel.weight_even
