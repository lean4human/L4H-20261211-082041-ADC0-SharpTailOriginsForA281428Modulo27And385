import Target
import Mathlib

open MvPolynomial

noncomputable def A281428.iterated (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (balaD 5)^[k] (X 1)

noncomputable def A281428.exponents (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

theorem A281428.exp_zero (a b : ℕ) : exponents a b 0 = a := by
  simp [exponents]

theorem A281428.exp_one (a b : ℕ) : exponents a b 1 = b := by
  simp [exponents]

theorem A281428.exp_degree (a b : ℕ) : (exponents a b).degree = a + b := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, exp_zero, exp_one]

theorem A281428.exp_eta (d : Fin 2 →₀ ℕ) : exponents (d 0) (d 1) = d := by
  ext i
  fin_cases i <;> simp [exp_zero, exp_one]

theorem A281428.homogeneous (k : ℕ) : (iterated k).IsHomogeneous (1 + 4*k) := by
  induction k with
  | zero => simpa [iterated] using (isHomogeneous_X (R := ℤ) (0+1 : Fin 2))
  | succ k hk =>
    simp only [iterated, Function.iterate_succ_apply'] at *
    unfold balaD
    have h0 := (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 5).mul
      (hk.pderiv (i := (0 : Fin 2)))
    have h1 := ((isHomogeneous_X (R := ℤ) (0 : Fin 2)).mul
      (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) 4)).mul
      (hk.pderiv (i := (1 : Fin 2)))
    have hdegree : 5 + (1 + 4 * k - 1) = 1 + 4 * (k + 1) := by omega
    rw [← hdegree]
    exact h0.add h1

theorem A281428.support_eval (p : MvPolynomial (Fin 2) ℤ) (d : ℕ)
    (h : p.IsHomogeneous d) :
    MvPolynomial.eval ![0,1] p = p.coeff (exponents 0 d) := by
  classical
  rw [MvPolynomial.eval_eq']
  let v := exponents 0 d
  calc
    _ = ∑ e ∈ p.support, if e = v then p.coeff v else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      have hd : e 0 + e 1 = d := by
        rw [← Fin.sum_univ_two, ← Finsupp.degree_eq_sum]
        rw [Finsupp.degree_eq_weight_one]
        exact h (MvPolynomial.mem_support_iff.mp he)
      rw [Fin.prod_univ_two]
      by_cases he0 : e 0 = 0
      · have hev : e = v := by
          rw [← exp_eta e, he0, show e 1 = d by omega]
        simp [hev, v, exp_zero]
      · have hne : e ≠ v := by
          intro hv
          apply he0
          rw [hv, exp_zero]
        simp [hne, zero_pow he0]
    _ = _ := by
      rw [Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hmem
        exact (MvPolynomial.notMem_support_iff.mp hmem).symm

theorem A281428.exp_le (a b c d : ℕ) :
    exponents a b ≤ exponents c d ↔ a ≤ c ∧ b ≤ d := by
  constructor
  · intro h
    exact ⟨by simpa [exp_zero] using h 0, by simpa [exp_one] using h 1⟩
  · intro h i
    fin_cases i
    · simpa [exp_zero] using h.1
    · simpa [exp_one] using h.2

theorem A281428.exp_add (a b c d : ℕ) :
    exponents a b + exponents c d = exponents (a+c) (b+d) := by
  ext i
  fin_cases i <;> simp [exp_zero, exp_one]

theorem A281428.exp_sub (a b c d : ℕ) :
    exponents a b - exponents c d = exponents (a-c) (b-d) := by
  ext i
  fin_cases i <;> simp [Finsupp.tsub_apply, exp_zero, exp_one]

theorem A281428.exp_single_zero (a : ℕ) : Finsupp.single (0 : Fin 2) a = exponents a 0 := by
  simp [exponents]

theorem A281428.exp_single_one (b : ℕ) : Finsupp.single (1 : Fin 2) b = exponents 0 b := by
  simp [exponents]

theorem A281428.coeff_D (p : MvPolynomial (Fin 2) ℤ) (a b : ℕ) :
    (balaD 5 p).coeff (exponents a b) =
      (if 5 ≤ b then p.coeff (exponents (a+1) (b-5)) * ((a : ℤ)+1) else 0) +
      (if 1 ≤ a ∧ 4 ≤ b then p.coeff (exponents (a-1) (b-3)) * ((b : ℤ)-3) else 0) := by
  classical
  unfold balaD
  have h0 : (X 1 : MvPolynomial (Fin 2) ℤ) ^ 5 = monomial (exponents 0 5) 1 := by
    rw [← exp_single_one, MvPolynomial.X_pow_eq_monomial]
  have h1 : (X 0 : MvPolynomial (Fin 2) ℤ) * X 1 ^ (5-1) = monomial (exponents 1 4) 1 := by
    rw [show (5 : ℕ) - 1 = 4 by decide, ← pow_one (X 0 : MvPolynomial (Fin 2) ℤ)]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      exp_single_zero, exp_single_one, MvPolynomial.monomial_mul_monomial, exp_add]
    simp
  rw [h0, h1, AddMonoidAlgebra.coeff_add]
  change (((monomial (exponents 0 5) 1 * pderiv 0 p).coeff (exponents a b)) +
    ((monomial (exponents 1 4) 1 * pderiv 1 p).coeff (exponents a b))) = _
  rw [MvPolynomial.coeff_monomial_mul', MvPolynomial.coeff_monomial_mul']
  simp only [exp_le, zero_le, true_and, one_mul, exp_sub, Nat.sub_zero,
    MvPolynomial.coeff_pderiv, exp_single_zero, exp_single_one, exp_add, exp_zero, exp_one,
    Nat.add_zero]
  by_cases hb : 4 ≤ b
  · simp only [hb, and_true]
    have hnat : b - 4 + 1 = b - 3 := by omega
    have hint : ((b-4 : ℕ) : ℤ) + 1 = (b : ℤ) - 3 := by omega
    rw [hnat, hint]
  · simp [hb]

noncomputable def A281428.coefficient (k a : ℕ) : ℤ :=
  if a ≤ 1+4*k then (iterated k).coeff (exponents a (1+4*k-a)) else 0

theorem A281428.coeff_step_zero (k : ℕ) :
    coefficient (k+1) 0 = coefficient k 1 := by
  unfold coefficient
  simp only [zero_le, ite_true, Nat.sub_zero, iterated, Function.iterate_succ_apply']
  rw [coeff_D]
  have h5 : 5 ≤ 1+4*(k+1) := by omega
  have h1 : 1 ≤ 1+4*k := by omega
  have hs : 1 + 4 * (k + 1) - 5 = 1 + 4*k - 1 := by omega
  simp [h5, h1, hs]

theorem A281428.coeff_step_succ (k a : ℕ) :
    coefficient (k+1) (a+1) =
      coefficient k (a+2) * ((a : ℤ)+2) + coefficient k a * (1+4*(k:ℤ)-(a:ℤ)) := by
  by_cases hg : a+1 ≤ 1+4*(k+1)
  · unfold coefficient
    simp only [hg, ite_true, iterated, Function.iterate_succ_apply']
    rw [coeff_D]
    have hleft : (5 ≤ 1+4*(k+1)-(a+1)) ↔ a+2 ≤ 1+4*k := by omega
    have hright : (1 ≤ a+1 ∧ 4 ≤ 1+4*(k+1)-(a+1)) ↔ a+1 ≤ 1+4*k := by omega
    simp only [hleft, hright]
    have hsub1 : 1 + 4 * (k+1) - (a+1) - 5 = 1 + 4*k - (a+2) := by omega
    have hsub2 : 1 + 4 * (k+1) - (a+1) - 3 = 1 + 4*k - a := by omega
    rw [hsub1, hsub2]
    have hrightFactor :
        ((1 + 4 * (k+1) - (a+1) : ℕ) : ℤ) - 3 = 1+4*(k:ℤ)-(a:ℤ) := by omega
    rw [hrightFactor]
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
    have ha : (a : ℤ) + 1 + 1 = (a : ℤ) + 2 := by omega
    rw [ha]
    congr 1
    · by_cases h : a+2 ≤ 1+4*k <;> simp [h]
    · by_cases h : a+1 ≤ 1+4*k
      · have h' : a ≤ 1+4*k := by omega
        simp [h, h']
      · by_cases h' : a ≤ 1+4*k
        · have heq : 1+4*(k:ℤ)-(a:ℤ) = 0 := by omega
          simp [h, heq]
        · simp [h, h']
  · have h0 : ¬ a ≤ 1+4*k := by omega
    have h2 : ¬ a+2 ≤ 1+4*k := by omega
    simp [coefficient, hg, h0, h2]

noncomputable def A281428.weighted (m k a : ℕ) : ZMod m :=
  (coefficient k a : ZMod m) * (a.factorial : ZMod m)

theorem A281428.weighted_zero (m k : ℕ) :
    weighted m (k+1) 0 = weighted m k 1 := by
  simp [weighted, coeff_step_zero]

theorem A281428.weighted_succ (m k a : ℕ) :
    weighted m (k+1) (a+1) =
      weighted m k (a+2) +
      ((a : ZMod m)+1)*(1+4*(k : ZMod m)-(a : ZMod m))*weighted m k a := by
  unfold weighted
  rw [coeff_step_succ, show a+2 = (a+1)+1 by omega,
    Nat.factorial_succ (a+1), Nat.factorial_succ a]
  push_cast
  ring

theorem A281428.weighted_vanish (m cutoff k a : ℕ)
    (hm : m ∣ cutoff.factorial) (ha : cutoff ≤ a) : weighted m k a = 0 := by
  unfold weighted
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hm.trans (Nat.factorial_dvd_factorial ha)), mul_zero]

theorem A281428.weighted_init (m a : ℕ) :
    weighted m 0 a = if a = 0 then 1 else 0 := by
  by_cases h : a = 0
  · subst a
    simp [weighted, coefficient, iterated, MvPolynomial.X, exp_single_one]
  · have hneq : exponents a (1-a) ≠ exponents 0 1 := by
      intro hEq
      apply h
      simpa [exp_zero] using congrArg (fun x : Fin 2 →₀ ℕ => x 0) hEq
    simp [weighted, coefficient, iterated, MvPolynomial.X, exp_single_one, Ne.symm hneq, h]

theorem A281428.weighted_value (m n : ℕ) :
    weighted m (2*n) 0 = (balaA 5 n 1 : ZMod m) := by
  simp only [weighted, coefficient, zero_le, ite_true]
  have he := support_eval (iterated (2*n)) _ (homogeneous _)
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [← he]
  simp [balaA, iterated]

def A281428.step (m cutoff : ℕ) (k : ZMod m) (v : List (ZMod m)) : List (ZMod m) :=
  List.ofFn (n := cutoff) fun i =>
    (v[i.val+1]?.getD 0) +
    match i.val with
    | 0 => 0
    | a+1 => ((a : ZMod m)+1)*(1+4*k-(a : ZMod m)) * (v[a]?.getD 0)

def A281428.state (m cutoff : ℕ) : ℕ → List (ZMod m)
  | 0 => List.ofFn (n := cutoff) fun i => if i.val = 0 then 1 else 0
  | k+1 => step m cutoff (k : ZMod m) (state m cutoff k)

theorem A281428.list_read {α : Type} (d : α) {t : ℕ} (f : Fin t → α) (a : ℕ) :
    ((List.ofFn f)[a]?.getD d) = if h : a < t then f ⟨a,h⟩ else d := by
  by_cases h : a < t
  · simp [h]
  · simp [h]

theorem A281428.read_state (m cutoff k a : ℕ) (hm : m ∣ cutoff.factorial) :
    (state m cutoff k)[a]?.getD 0 = weighted m k a := by
  induction k generalizing a with
  | zero =>
    rw [state, list_read, weighted_init]
    split
    · rfl
    · rename_i h
      by_cases ha : a = 0
      · subst a
        have hc : cutoff = 0 := Nat.eq_zero_of_not_pos h
        subst cutoff
        have hm1 : m = 1 := by simpa using hm
        subst m
        exact Subsingleton.elim _ _
      · simp [ha]
  | succ k ih =>
    rw [state, step, list_read]
    split
    · cases a with
      | zero => simpa [ih] using (weighted_zero m k).symm
      | succ a => simpa [ih] using (weighted_succ m k a).symm
    · rename_i h
      exact (weighted_vanish m cutoff (k+1) a hm (Nat.le_of_not_gt h)).symm

def A281428.output (m cutoff n : ℕ) : ZMod m :=
  (state m cutoff (2*n))[0]?.getD 0

theorem A281428.output_spec (m cutoff n : ℕ) (hm : m ∣ cutoff.factorial) :
    output m cutoff n = (balaA 5 n 1 : ZMod m) := by
  rw [output, read_state m cutoff _ _ hm, weighted_value]


theorem A281428.state_succ (m cutoff k : ℕ) :
    state m cutoff (k+1) = step m cutoff (k : ZMod m) (state m cutoff k) := rfl

def A281428.advance (m cutoff : ℕ) : ℕ → ℕ → List (ZMod m) → List (ZMod m)
  | 0, _, v => v
  | steps+1, k, v => advance m cutoff steps (k+1) (step m cutoff (k : ZMod m) v)

theorem A281428.advance_state (m cutoff steps k : ℕ) :
    advance m cutoff steps k (state m cutoff k) = state m cutoff (k+steps) := by
  induction steps generalizing k with
  | zero => rfl
  | succ steps ih =>
    rw [advance, ← state_succ, ih]
    congr 1
    omega

theorem A281428.checkpoint0 : state 27 9 0 = [1, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem A281428.checkpoint8 : state 27 9 8 = [8, 0, 25, 0, 0, 0, 18, 0, 9] := by
  rw [← advance_state 27 9 8 0, checkpoint0]
  decide

theorem A281428.checkpoint16 : state 27 9 16 = [26, 0, 3, 0, 15, 0, 9, 0, 0] := by
  rw [← advance_state 27 9 8 8, checkpoint8]
  decide

theorem A281428.checkpoint24 : state 27 9 24 = [26, 0, 8, 0, 6, 0, 9, 0, 0] := by
  rw [← advance_state 27 9 8 16, checkpoint16]
  decide

theorem A281428.checkpoint32 : state 27 9 32 = [26, 0, 22, 0, 0, 0, 9, 0, 18] := by
  rw [← advance_state 27 9 8 24, checkpoint24]
  decide

theorem A281428.checkpoint40 : state 27 9 40 = [17, 0, 18, 0, 24, 0, 0, 0, 0] := by
  rw [← advance_state 27 9 8 32, checkpoint32]
  decide

theorem A281428.checkpoint48 : state 27 9 48 = [17, 0, 14, 0, 24, 0, 0, 0, 18] := by
  rw [← advance_state 27 9 8 40, checkpoint40]
  decide

theorem A281428.checkpoint56 : state 27 9 56 = [17, 0, 19, 0, 0, 0, 0, 0, 0] := by
  rw [← advance_state 27 9 8 48, checkpoint48]
  decide

theorem A281428.checkpoint64 : state 27 9 64 = [8, 0, 6, 0, 6, 0, 18, 0, 0] := by
  rw [← advance_state 27 9 8 56, checkpoint56]
  decide

theorem A281428.checkpoint72 : state 27 9 72 = [8, 0, 20, 0, 15, 0, 18, 0, 9] := by
  rw [← advance_state 27 9 8 64, checkpoint64]
  decide

theorem A281428.checkpoint80 : state 27 9 80 = [8, 0, 16, 0, 0, 0, 18, 0, 9] := by
  rw [← advance_state 27 9 8 72, checkpoint72]
  decide

theorem A281428.checkpoint88 : state 27 9 88 = [26, 0, 21, 0, 15, 0, 9, 0, 0] := by
  rw [← advance_state 27 9 8 80, checkpoint80]
  decide

theorem A281428.checkpoint96 : state 27 9 96 = [26, 0, 26, 0, 6, 0, 9, 0, 0] := by
  rw [← advance_state 27 9 8 88, checkpoint88]
  decide

theorem A281428.checkpoint104 : state 27 9 104 = [26, 0, 13, 0, 0, 0, 9, 0, 18] := by
  rw [← advance_state 27 9 8 96, checkpoint96]
  decide

theorem A281428.checkpoint112 : state 27 9 112 = [17, 0, 9, 0, 24, 0, 0, 0, 0] := by
  rw [← advance_state 27 9 8 104, checkpoint104]
  decide

theorem A281428.checkpoint120 : state 27 9 120 = [17, 0, 5, 0, 24, 0, 0, 0, 18] := by
  rw [← advance_state 27 9 8 112, checkpoint112]
  decide

theorem A281428.checkpoint128 : state 27 9 128 = [17, 0, 10, 0, 0, 0, 0, 0, 0] := by
  rw [← advance_state 27 9 8 120, checkpoint120]
  decide

theorem A281428.checkpoint136 : state 27 9 136 = [8, 0, 24, 0, 6, 0, 18, 0, 0] := by
  rw [← advance_state 27 9 8 128, checkpoint128]
  decide

theorem A281428.checkpoint144 : state 27 9 144 = [8, 0, 11, 0, 15, 0, 18, 0, 9] := by
  rw [← advance_state 27 9 8 136, checkpoint136]
  decide

theorem A281428.output27_0 : output 27 9 0 = 1 := by
  unfold output
  change (state 27 9 0)[0]?.getD 0 = _
  rw [checkpoint0]
  decide

theorem A281428.output27_1 : output 27 9 1 = 1 := by
  unfold output
  change (state 27 9 2)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 0, checkpoint0]
  decide

theorem A281428.output27_2 : output 27 9 2 = 17 := by
  unfold output
  change (state 27 9 4)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 0, checkpoint0]
  decide

theorem A281428.output27_3 : output 27 9 3 = 1 := by
  unfold output
  change (state 27 9 6)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 0, checkpoint0]
  decide

theorem A281428.output27_4 : output 27 9 4 = 8 := by
  unfold output
  change (state 27 9 8)[0]?.getD 0 = _
  rw [checkpoint8]
  decide

theorem A281428.output27_5 : output 27 9 5 = 19 := by
  unfold output
  change (state 27 9 10)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 8, checkpoint8]
  decide

theorem A281428.output27_6 : output 27 9 6 = 17 := by
  unfold output
  change (state 27 9 12)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 8, checkpoint8]
  decide

theorem A281428.output27_7 : output 27 9 7 = 1 := by
  unfold output
  change (state 27 9 14)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 8, checkpoint8]
  decide

theorem A281428.output27_8 : output 27 9 8 = 26 := by
  unfold output
  change (state 27 9 16)[0]?.getD 0 = _
  rw [checkpoint16]
  decide

theorem A281428.output27_9 : output 27 9 9 = 19 := by
  unfold output
  change (state 27 9 18)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 16, checkpoint16]
  decide

theorem A281428.output27_10 : output 27 9 10 = 17 := by
  unfold output
  change (state 27 9 20)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 16, checkpoint16]
  decide

theorem A281428.output27_11 : output 27 9 11 = 10 := by
  unfold output
  change (state 27 9 22)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 16, checkpoint16]
  decide

theorem A281428.output27_12 : output 27 9 12 = 26 := by
  unfold output
  change (state 27 9 24)[0]?.getD 0 = _
  rw [checkpoint24]
  decide

theorem A281428.output27_13 : output 27 9 13 = 19 := by
  unfold output
  change (state 27 9 26)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 24, checkpoint24]
  decide

theorem A281428.output27_14 : output 27 9 14 = 8 := by
  unfold output
  change (state 27 9 28)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 24, checkpoint24]
  decide

theorem A281428.output27_15 : output 27 9 15 = 10 := by
  unfold output
  change (state 27 9 30)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 24, checkpoint24]
  decide

theorem A281428.output27_16 : output 27 9 16 = 26 := by
  unfold output
  change (state 27 9 32)[0]?.getD 0 = _
  rw [checkpoint32]
  decide

theorem A281428.output27_17 : output 27 9 17 = 1 := by
  unfold output
  change (state 27 9 34)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 32, checkpoint32]
  decide

theorem A281428.output27_18 : output 27 9 18 = 8 := by
  unfold output
  change (state 27 9 36)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 32, checkpoint32]
  decide

theorem A281428.output27_19 : output 27 9 19 = 10 := by
  unfold output
  change (state 27 9 38)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 32, checkpoint32]
  decide

theorem A281428.output27_20 : output 27 9 20 = 17 := by
  unfold output
  change (state 27 9 40)[0]?.getD 0 = _
  rw [checkpoint40]
  decide

theorem A281428.output27_21 : output 27 9 21 = 1 := by
  unfold output
  change (state 27 9 42)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 40, checkpoint40]
  decide

theorem A281428.output27_22 : output 27 9 22 = 8 := by
  unfold output
  change (state 27 9 44)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 40, checkpoint40]
  decide

theorem A281428.output27_23 : output 27 9 23 = 19 := by
  unfold output
  change (state 27 9 46)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 40, checkpoint40]
  decide

theorem A281428.output27_24 : output 27 9 24 = 17 := by
  unfold output
  change (state 27 9 48)[0]?.getD 0 = _
  rw [checkpoint48]
  decide

theorem A281428.output27_25 : output 27 9 25 = 1 := by
  unfold output
  change (state 27 9 50)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 48, checkpoint48]
  decide

theorem A281428.output27_26 : output 27 9 26 = 26 := by
  unfold output
  change (state 27 9 52)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 48, checkpoint48]
  decide

theorem A281428.output27_27 : output 27 9 27 = 19 := by
  unfold output
  change (state 27 9 54)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 48, checkpoint48]
  decide

theorem A281428.output27_28 : output 27 9 28 = 17 := by
  unfold output
  change (state 27 9 56)[0]?.getD 0 = _
  rw [checkpoint56]
  decide

theorem A281428.output27_29 : output 27 9 29 = 10 := by
  unfold output
  change (state 27 9 58)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 56, checkpoint56]
  decide

theorem A281428.output27_30 : output 27 9 30 = 26 := by
  unfold output
  change (state 27 9 60)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 56, checkpoint56]
  decide

theorem A281428.output27_31 : output 27 9 31 = 19 := by
  unfold output
  change (state 27 9 62)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 56, checkpoint56]
  decide

theorem A281428.output27_32 : output 27 9 32 = 8 := by
  unfold output
  change (state 27 9 64)[0]?.getD 0 = _
  rw [checkpoint64]
  decide

theorem A281428.output27_33 : output 27 9 33 = 10 := by
  unfold output
  change (state 27 9 66)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 64, checkpoint64]
  decide

theorem A281428.output27_34 : output 27 9 34 = 26 := by
  unfold output
  change (state 27 9 68)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 64, checkpoint64]
  decide

theorem A281428.output27_35 : output 27 9 35 = 1 := by
  unfold output
  change (state 27 9 70)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 64, checkpoint64]
  decide

theorem A281428.output27_36 : output 27 9 36 = 8 := by
  unfold output
  change (state 27 9 72)[0]?.getD 0 = _
  rw [checkpoint72]
  decide

theorem A281428.output27_37 : output 27 9 37 = 10 := by
  unfold output
  change (state 27 9 74)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 72, checkpoint72]
  decide

theorem A281428.output27_38 : output 27 9 38 = 17 := by
  unfold output
  change (state 27 9 76)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 72, checkpoint72]
  decide

theorem A281428.output27_39 : output 27 9 39 = 1 := by
  unfold output
  change (state 27 9 78)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 72, checkpoint72]
  decide

theorem A281428.output27_40 : output 27 9 40 = 8 := by
  unfold output
  change (state 27 9 80)[0]?.getD 0 = _
  rw [checkpoint80]
  decide

theorem A281428.output27_41 : output 27 9 41 = 19 := by
  unfold output
  change (state 27 9 82)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 80, checkpoint80]
  decide

theorem A281428.output27_42 : output 27 9 42 = 17 := by
  unfold output
  change (state 27 9 84)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 80, checkpoint80]
  decide

theorem A281428.output27_43 : output 27 9 43 = 1 := by
  unfold output
  change (state 27 9 86)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 80, checkpoint80]
  decide

theorem A281428.output27_44 : output 27 9 44 = 26 := by
  unfold output
  change (state 27 9 88)[0]?.getD 0 = _
  rw [checkpoint88]
  decide

theorem A281428.output27_45 : output 27 9 45 = 19 := by
  unfold output
  change (state 27 9 90)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 88, checkpoint88]
  decide

theorem A281428.output27_46 : output 27 9 46 = 17 := by
  unfold output
  change (state 27 9 92)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 88, checkpoint88]
  decide

theorem A281428.output27_47 : output 27 9 47 = 10 := by
  unfold output
  change (state 27 9 94)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 88, checkpoint88]
  decide

theorem A281428.output27_48 : output 27 9 48 = 26 := by
  unfold output
  change (state 27 9 96)[0]?.getD 0 = _
  rw [checkpoint96]
  decide

theorem A281428.output27_49 : output 27 9 49 = 19 := by
  unfold output
  change (state 27 9 98)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 96, checkpoint96]
  decide

theorem A281428.output27_50 : output 27 9 50 = 8 := by
  unfold output
  change (state 27 9 100)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 96, checkpoint96]
  decide

theorem A281428.output27_51 : output 27 9 51 = 10 := by
  unfold output
  change (state 27 9 102)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 96, checkpoint96]
  decide

theorem A281428.output27_52 : output 27 9 52 = 26 := by
  unfold output
  change (state 27 9 104)[0]?.getD 0 = _
  rw [checkpoint104]
  decide

theorem A281428.output27_53 : output 27 9 53 = 1 := by
  unfold output
  change (state 27 9 106)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 104, checkpoint104]
  decide

theorem A281428.output27_54 : output 27 9 54 = 8 := by
  unfold output
  change (state 27 9 108)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 104, checkpoint104]
  decide

theorem A281428.output27_55 : output 27 9 55 = 10 := by
  unfold output
  change (state 27 9 110)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 104, checkpoint104]
  decide

theorem A281428.output27_56 : output 27 9 56 = 17 := by
  unfold output
  change (state 27 9 112)[0]?.getD 0 = _
  rw [checkpoint112]
  decide

theorem A281428.output27_57 : output 27 9 57 = 1 := by
  unfold output
  change (state 27 9 114)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 112, checkpoint112]
  decide

theorem A281428.output27_58 : output 27 9 58 = 8 := by
  unfold output
  change (state 27 9 116)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 112, checkpoint112]
  decide

theorem A281428.output27_59 : output 27 9 59 = 19 := by
  unfold output
  change (state 27 9 118)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 112, checkpoint112]
  decide

theorem A281428.output27_60 : output 27 9 60 = 17 := by
  unfold output
  change (state 27 9 120)[0]?.getD 0 = _
  rw [checkpoint120]
  decide

theorem A281428.output27_61 : output 27 9 61 = 1 := by
  unfold output
  change (state 27 9 122)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 120, checkpoint120]
  decide

theorem A281428.output27_62 : output 27 9 62 = 26 := by
  unfold output
  change (state 27 9 124)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 120, checkpoint120]
  decide

theorem A281428.output27_63 : output 27 9 63 = 19 := by
  unfold output
  change (state 27 9 126)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 120, checkpoint120]
  decide

theorem A281428.output27_64 : output 27 9 64 = 17 := by
  unfold output
  change (state 27 9 128)[0]?.getD 0 = _
  rw [checkpoint128]
  decide

theorem A281428.output27_65 : output 27 9 65 = 10 := by
  unfold output
  change (state 27 9 130)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 128, checkpoint128]
  decide

theorem A281428.output27_66 : output 27 9 66 = 26 := by
  unfold output
  change (state 27 9 132)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 128, checkpoint128]
  decide

theorem A281428.output27_67 : output 27 9 67 = 19 := by
  unfold output
  change (state 27 9 134)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 128, checkpoint128]
  decide

theorem A281428.output27_68 : output 27 9 68 = 8 := by
  unfold output
  change (state 27 9 136)[0]?.getD 0 = _
  rw [checkpoint136]
  decide

theorem A281428.output27_69 : output 27 9 69 = 10 := by
  unfold output
  change (state 27 9 138)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 136, checkpoint136]
  decide

theorem A281428.output27_70 : output 27 9 70 = 26 := by
  unfold output
  change (state 27 9 140)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 136, checkpoint136]
  decide

theorem A281428.output27_71 : output 27 9 71 = 1 := by
  unfold output
  change (state 27 9 142)[0]?.getD 0 = _
  rw [← advance_state 27 9 6 136, checkpoint136]
  decide

theorem A281428.output27_72 : output 27 9 72 = 8 := by
  unfold output
  change (state 27 9 144)[0]?.getD 0 = _
  rw [checkpoint144]
  decide

theorem A281428.output27_73 : output 27 9 73 = 10 := by
  unfold output
  change (state 27 9 146)[0]?.getD 0 = _
  rw [← advance_state 27 9 2 144, checkpoint144]
  decide

theorem A281428.output27_74 : output 27 9 74 = 17 := by
  unfold output
  change (state 27 9 148)[0]?.getD 0 = _
  rw [← advance_state 27 9 4 144, checkpoint144]
  decide

theorem A281428.state27_base : state 27 9 (4+108) = state 27 9 4 := by
  change state 27 9 112 = _
  rw [checkpoint112, ← advance_state 27 9 4 0, checkpoint0]
  decide

theorem A281428.state27_period (k : ℕ) (hk : 4 ≤ k) :
    state 27 9 (k+108) = state 27 9 k := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t with
  | zero => exact state27_base
  | succ t ih =>
    rw [show 4 + (t+1) + 108 = (4+t+108)+1 by omega,
      show 4 + (t+1) = (4+t)+1 by omega, state_succ, state_succ 27 9 (4+t), ih]
    have hcast : ((4+t+108 : ℕ) : ZMod 27) = ((4+t : ℕ) : ZMod 27) := by
      push_cast
      have hz : (108 : ZMod 27) = 0 := by decide
      rw [hz, add_zero]
    rw [hcast]

theorem A281428.output27_period54 (n : ℕ) (hn : 2 ≤ n) :
    output 27 9 (n+54) = output 27 9 n := by
  unfold output
  rw [show 2*(n+54) = 2*n+108 by omega, state27_period (2*n) (by omega)]

theorem A281428.output27_period18 (n : ℕ) (hn : 2 ≤ n) :
    output 27 9 (n+18) = output 27 9 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hh : n < 56
    · interval_cases n <;>
        simp only [Nat.reduceAdd, output27_2, output27_3, output27_4, output27_5,
          output27_6, output27_7, output27_8, output27_9, output27_10, output27_11,
          output27_12, output27_13, output27_14, output27_15, output27_16, output27_17,
          output27_18, output27_19, output27_20, output27_21, output27_22, output27_23,
          output27_24, output27_25, output27_26, output27_27, output27_28, output27_29,
          output27_30, output27_31, output27_32, output27_33, output27_34, output27_35,
          output27_36, output27_37, output27_38, output27_39, output27_40, output27_41,
          output27_42, output27_43, output27_44, output27_45, output27_46, output27_47,
          output27_48, output27_49, output27_50, output27_51, output27_52, output27_53,
          output27_54, output27_55, output27_56, output27_57, output27_58, output27_59,
          output27_60, output27_61, output27_62, output27_63, output27_64, output27_65,
          output27_66, output27_67, output27_68, output27_69, output27_70, output27_71,
          output27_72, output27_73]
    · have h0 : 2 ≤ n-54 := by omega
      have h1 := output27_period54 (n-54) h0
      have h2 := output27_period54 (n-54+18) (by omega)
      rw [show n-54+54=n by omega] at h1
      rw [show n-54+18+54=n+18 by omega] at h2
      rw [h1, h2]
      exact ih (n-54) (by omega) h0

theorem A281428.output27_nonperiod (p : ℕ) (hp : 0 < p) (hp' : p < 18) :
    ∃ w, 2 ≤ w ∧ output 27 9 (w+p) ≠ output 27 9 w := by
  by_cases h4 : p = 4
  · subst p
    refine ⟨4, by decide, ?_⟩
    rw [show (4+4 : ℕ) = 8 by decide, output27_8, output27_4]
    decide
  by_cases h8 : p = 8
  · subst p
    refine ⟨3, by decide, ?_⟩
    rw [show (3+8 : ℕ) = 11 by decide, output27_11, output27_3]
    decide
  refine ⟨2, by decide, ?_⟩
  interval_cases p
  · rw [show (2+1 : ℕ) = 3 by decide, output27_3, output27_2]
    decide
  · rw [show (2+2 : ℕ) = 4 by decide, output27_4, output27_2]
    decide
  · rw [show (2+3 : ℕ) = 5 by decide, output27_5, output27_2]
    decide
  · omega
  · rw [show (2+5 : ℕ) = 7 by decide, output27_7, output27_2]
    decide
  · rw [show (2+6 : ℕ) = 8 by decide, output27_8, output27_2]
    decide
  · rw [show (2+7 : ℕ) = 9 by decide, output27_9, output27_2]
    decide
  · omega
  · rw [show (2+9 : ℕ) = 11 by decide, output27_11, output27_2]
    decide
  · rw [show (2+10 : ℕ) = 12 by decide, output27_12, output27_2]
    decide
  · rw [show (2+11 : ℕ) = 13 by decide, output27_13, output27_2]
    decide
  · rw [show (2+12 : ℕ) = 14 by decide, output27_14, output27_2]
    decide
  · rw [show (2+13 : ℕ) = 15 by decide, output27_15, output27_2]
    decide
  · rw [show (2+14 : ℕ) = 16 by decide, output27_16, output27_2]
    decide
  · rw [show (2+15 : ℕ) = 17 by decide, output27_17, output27_2]
    decide
  · rw [show (2+16 : ℕ) = 18 by decide, output27_18, output27_2]
    decide
  · rw [show (2+17 : ℕ) = 19 by decide, output27_19, output27_2]
    decide

theorem A281428.output27_repeat (n t : ℕ) (hn : 2 ≤ n) :
    output 27 9 (n+54*t) = output 27 9 n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n+54*(t+1)=n+54*t+54 by omega, output27_period54 _ (by omega), ih]

theorem A281428.output27_least (p : ℕ) (hp : 0 < p) (hp' : p < 18) :
    ¬ ∃ N, ∀ n, N ≤ n → output 27 9 (n+p) = output 27 9 n := by
  rintro ⟨N,hN⟩
  obtain ⟨w,hw,hwitness⟩ := output27_nonperiod p hp hp'
  have h := hN (w+54*N) (by omega)
  rw [show w+54*N+p=w+p+54*N by omega, output27_repeat _ _ (by omega),
    output27_repeat _ _ hw] at h
  exact hwitness h

theorem A281428.step_zeros (m cutoff : ℕ) (k : ZMod m) :
    step m cutoff k (List.replicate cutoff 0) = List.replicate cutoff 0 := by
  apply List.ext_getElem
  · simp [step]
  · intro a ha hb
    have hz (b : ℕ) : ((List.replicate cutoff (0 : ZMod m))[b]?.getD 0) = 0 := by
      by_cases h : b < cutoff <;> simp [h]
    rw [List.getElem_replicate]
    simp only [step, List.getElem_ofFn, hz, zero_add]
    cases a <;> simp

theorem A281428.state385_init :
    state 385 11 8 = [315, 0, 105, 0, 315, 0, 350, 0, 0, 0, 0] := by decide

theorem A281428.state385_stop : state 385 11 12 = List.replicate 11 0 := by
  rw [← advance_state 385 11 4 8, state385_init]
  decide

theorem A281428.state385_zeros (k : ℕ) (hk : 12 ≤ k) :
    state 385 11 k = List.replicate 11 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t with
  | zero => exact state385_stop
  | succ t ih =>
    rw [show 12+(t+1)=12+t+1 by omega, state_succ, ih, step_zeros]

theorem A281428.output_tail (n : ℕ) (hn : 6 ≤ n) :
    balaA 5 n 1 ≡ 0 [ZMOD 385] := by
  change balaA 5 n 1 ≡ 0 [ZMOD ((385 : ℕ) : ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff _ _ 385, ← output_spec 385 11 n (by decide)]
  simp [output, state385_zeros (2*n) (by omega)]

theorem A281428.output385_5 : output 385 11 5 = 105 := by
  unfold output
  change (state 385 11 10)[0]?.getD 0 = _
  rw [← advance_state 385 11 2 8, state385_init]
  decide

theorem A281428.mod27 (n : ℕ) :
    output 27 9 n = (balaA 5 n 1 : ZMod 27) :=
  output_spec 27 9 n (by decide)

theorem A281428.prime_value (m cutoff n : ℕ) (hm : m ∣ cutoff.factorial)
    (r : ℤ) (hr : output m cutoff n = (r : ZMod m)) :
    balaA 5 n 1 ≡ r [ZMOD (m : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff _ _ m, ← output_spec m cutoff n hm, hr]

theorem A281428.zeroTail5 (n : ℕ) (hn : 3 ≤ n) :
    balaA 5 n 1 ≡ 0 [ZMOD 5] := by
  by_cases h : 6 ≤ n
  · exact (output_tail n h).of_dvd (by decide)
  · interval_cases n <;> exact prime_value 5 5 _ (by decide) 0 (by decide)

theorem A281428.zeroTail7 (n : ℕ) (hn : 4 ≤ n) :
    balaA 5 n 1 ≡ 0 [ZMOD 7] := by
  by_cases h : 6 ≤ n
  · exact (output_tail n h).of_dvd (by decide)
  · interval_cases n <;> exact prime_value 7 7 _ (by decide) 0 (by decide)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_, A281428.output_tail,
    A281428.prime_value 385 11 5 (by decide) 105 A281428.output385_5,
    ⟨A281428.zeroTail5, ?_⟩, ⟨A281428.zeroTail7, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n hn
    change balaA 5 (n+18) 1 ≡ balaA 5 n 1 [ZMOD ((27 : ℕ) : ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff _ _ 27, ← A281428.mod27, ← A281428.mod27]
    exact A281428.output27_period18 n hn
  · intro h
    have h19 := h 1 (by decide)
    change balaA 5 19 1 ≡ balaA 5 1 1 [ZMOD ((27 : ℕ) : ℤ)] at h19
    rw [← ZMod.intCast_eq_intCast_iff _ _ 27, ← A281428.mod27, ← A281428.mod27,
      A281428.output27_19, A281428.output27_1] at h19
    exact (by decide : (10 : ZMod 27) ≠ 1) h19
  · intro p hp hp' h
    apply A281428.output27_least p hp hp'
    obtain ⟨N,hN⟩ := h
    refine ⟨N, fun n hn => ?_⟩
    rw [A281428.mod27, A281428.mod27, ZMod.intCast_eq_intCast_iff]
    exact hN n hn
  · intro h
    have hi := A281428.prime_value 5 5 2 (by decide) 2 (by decide)
    exact (by decide : ¬ (2 : ℤ) ≡ 0 [ZMOD 5]) (hi.symm.trans h)
  · intro h
    have hi := A281428.prime_value 7 7 3 (by decide) 4 (by decide)
    exact (by decide : ¬ (4 : ℤ) ≡ 0 [ZMOD 7]) (hi.symm.trans h)
  · intro n hn
    exact (A281428.output_tail n hn).of_dvd (by decide)
  · intro h
    have hi := A281428.prime_value 11 11 5 (by decide) 6 (by decide)
    exact (by decide : ¬ (6 : ℤ) ≡ 0 [ZMOD 11]) (hi.symm.trans h)
