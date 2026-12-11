import Mathlib

-- Source §1: R = ℤ[s,c]/(c^2 - s^2 - 1), D_b s = c^b, D_b c = s c^(b-1).
-- We work on ℤ[s,c] with s = X 0, c = X 1; D_b preserves the ideal (c^2-s^2-1)
-- and E(f) = f(0,1) vanishes on it, so E(D_b^k f) is the same as in R.
noncomputable def balaD (b : ℕ) (f : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 1 ^ b * MvPolynomial.pderiv 0 f +
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ (b - 1) * MvPolynomial.pderiv 1 f

-- Source eq. (coeff): A_b(n,e) = E(D_b^{2n} c^e).
noncomputable def balaA (b n e : ℕ) : ℤ :=
  MvPolynomial.eval ![0, 1] ((balaD b)^[2 * n] (MvPolynomial.X 1 ^ e))

-- Theorem 1 (thm:sharp), with u(n) = A_5(n,1) (A281428).
def wishpool_target_prop : Prop :=
  let u : ℕ → ℤ := fun n => balaA 5 n 1
  -- period 18 modulo 27 from index 2
  (∀ n : ℕ, 2 ≤ n → u (n + 18) ≡ u n [ZMOD 27]) ∧
  -- exact origin 2: the period does not hold from index 1
  ¬ (∀ n : ℕ, 1 ≤ n → u (n + 18) ≡ u n [ZMOD 27]) ∧
  -- least eventual period: no smaller positive eventual period
  (∀ P : ℕ, 0 < P → P < 18 → ¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → u (n + P) ≡ u n [ZMOD 27]) ∧
  -- divisibility by 385 from 6, and u(5) ≡ 105 (mod 385)
  (∀ n : ℕ, 6 ≤ n → u n ≡ 0 [ZMOD 385]) ∧ u 5 ≡ 105 [ZMOD 385] ∧
  -- exact zero-tail origins modulo 5, 7, 11 are 3, 4, 6
  ((∀ n : ℕ, 3 ≤ n → u n ≡ 0 [ZMOD 5]) ∧ ¬ u 2 ≡ 0 [ZMOD 5]) ∧
  ((∀ n : ℕ, 4 ≤ n → u n ≡ 0 [ZMOD 7]) ∧ ¬ u 3 ≡ 0 [ZMOD 7]) ∧
  ((∀ n : ℕ, 6 ≤ n → u n ≡ 0 [ZMOD 11]) ∧ ¬ u 5 ≡ 0 [ZMOD 11])
