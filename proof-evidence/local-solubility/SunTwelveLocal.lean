import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

namespace SunTwelve

abbrev triples : List (ℕ × ℕ × ℕ) :=
  [(1, 7, 64), (1, 11, 12), (1, 11, 60), (2, 1, 25), (2, 1, 65), (2, 11, 4),
    (2, 11, 20), (2, 11, 60), (4, 2, 9), (4, 7, 64), (5, 11, 60), (6, 1, 10)]

private theorem cast_ne_two_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro hz
  have hd : (p : ℤ) ∣ (2 : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using hz)
  have hp' : p ∣ 2 := by exact_mod_cast hd
  exact hp ((Nat.dvd_prime Nat.prime_two).mp hp' |>.resolve_left
    (Fact.out : p.Prime).ne_one)

/-- Over an odd prime field, the two square terms with nonzero coefficients
represent every nonzero value with at least one nonzero coordinate. -/
private theorem weightedSquares {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {c h : ZMod p} (hc : c ≠ 0) (hh : h ≠ 0) :
    ∃ y w : ZMod p, c * y ^ 2 + w ^ 2 = h ∧ (y ≠ 0 ∨ w ≠ 0) := by
  open Polynomial in
  have d₁ : (C c * X ^ 2 : (ZMod p)[X]).degree = 2 := by
    rw [degree_C_mul hc, degree_X_pow]
    rfl
  open Polynomial in
  have d₂ : (X ^ 2 - C h : (ZMod p)[X]).degree = 2 := degree_X_pow_sub_C (by decide) _
  obtain ⟨y, w, he⟩ := FiniteField.exists_root_sum_quadratic d₁ d₂ (by
    rw [ZMod.card, (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp])
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, ← add_sub_assoc, sub_eq_zero] at he
  refine ⟨y, w, he, ?_⟩
  by_contra hn
  push Not at hn
  simp [hn.1, hn.2, hh.symm] at he

private theorem odd_lift {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {c N u : ℤ} (hc : (c : ZMod p) ≠ 0) (hu : (u : ZMod p) ≠ 0)
    (h : c * u ^ 2 ≡ N [ZMOD (p : ℤ)]) (j : ℕ) :
    ∃ v : ℤ, c * v ^ 2 ≡ N [ZMOD (p : ℤ) ^ (j + 1)] ∧ (v : ZMod p) ≠ 0 := by
  induction j with
  | zero => exact ⟨u, by simpa using h, hu⟩
  | succ j ih =>
    obtain ⟨v, hv, hvp⟩ := ih
    obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp hv
    let k : ℤ := (p : ℤ) ^ (j + 1)
    change N = c * v ^ 2 + k * q at hq
    let deriv : ZMod p := (2 : ZMod p) * (c : ZMod p) * (v : ZMod p)
    have hd : deriv ≠ 0 := mul_ne_zero (mul_ne_zero (cast_ne_two_zero hp) hc) hvp
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective ((q : ZMod p) / deriv)
    have ht' : (2 * c * v * t : ℤ) ≡ q [ZMOD (p : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      push_cast
      change deriv * (t : ZMod p) = (q : ZMod p)
      rw [ht, mul_comm, div_mul_cancel₀ _ hd]
    have hk : (p : ℤ) ∣ k := dvd_pow_self _ (by omega)
    have hk' : (k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hk
    have ht'' : 2 * c * v * t + c * k * t ^ 2 ≡ q [ZMOD (p : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      push_cast
      rw [hk']
      simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr ht'
    obtain ⟨s, hs⟩ := Int.modEq_iff_add_fac.mp ht''
    refine ⟨v + k * t, Int.modEq_iff_add_fac.mpr ⟨s, ?_⟩, ?_⟩
    · rw [hq, hs, pow_succ (p : ℤ) (j+1)]
      change c * v ^ 2 + k * (2 * c * v * t + c * k * t ^ 2 + (p : ℤ) * s) =
        c * (v + k * t) ^ 2 + k * (p : ℤ) * s
      ring
    · push_cast
      simpa [hk'] using hvp

private theorem two_lift {c u N : ℤ} (hc : c ≡ 1 [ZMOD 2]) (hu : u ≡ 1 [ZMOD 2])
    (h : c * u ^ 2 ≡ N [ZMOD 8]) (j : ℕ) :
    ∃ v : ℤ, c * v ^ 2 ≡ N [ZMOD (2 : ℤ) ^ (j + 3)] ∧ v ≡ 1 [ZMOD 2] := by
  induction j with
  | zero => exact ⟨u, by simpa using h, hu⟩
  | succ j ih =>
    obtain ⟨v, hv, ho⟩ := ih
    obtain ⟨q, hq⟩ := Int.modEq_iff_add_fac.mp hv
    let k : ℤ := (2 : ℤ) ^ (j + 2)
    let t : ℤ := (2 : ℤ) ^ (j + 1)
    have hk : k = 2 * t := by dsimp [k,t]; rw [pow_succ, mul_comm]
    have hN : N = c * v ^ 2 + (2 * k) * q := by
      rw [hq, show (2 : ℤ) ^ (j + 3) = 2 * k by dsimp [k]; rw [pow_succ, mul_comm]]
    have ht : (2 : ℤ) ∣ t := dvd_pow_self _ (by omega)
    have hk' : k ≡ 0 [ZMOD 2] := Int.modEq_zero_iff_dvd.mpr ⟨t, hk⟩
    have hq' : c * v * q + c * t * q ^ 2 ≡ q [ZMOD 2] := by
      simpa using ((hc.mul ho).mul_right q).add ((hc.mul (Int.modEq_zero_iff_dvd.mpr ht)).mul_right (q ^ 2))
    obtain ⟨s, hs⟩ := Int.modEq_iff_add_fac.mp hq'
    refine ⟨v + k * q, Int.modEq_iff_add_fac.mpr ⟨s, ?_⟩, ?_⟩
    · rw [hN, show (2 : ℤ) ^ (j + 1 + 3) = 2 * (2 * k) by dsimp [k]; ring_nf]
      linear_combination 2 * k * hs - c * k * q ^ 2 * hk
    · simpa using ho.add (hk'.mul_right q)


private theorem twoSeeds {a b m : ℕ} (habm : (a, b, m) ∈ triples) (r : Fin 8) :
    ∃ x : Fin 2, ∃ y : Fin 3, ∃ z : Fin 2,
      (m * r.val) % 8 = (m * (a * x.val ^ 6 + y.val ^ 2) + b * z.val ^ 4 + 1) % 8 := by
  simp only [triples, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at habm
  rcases habm with h|h|h|h|h|h|h|h|h|h|h|h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> revert r <;> decide +kernel

private theorem oddSeeds {a b m p : ℕ} (habm : (a, b, m) ∈ triples)
    (hp : p.Prime) (hp₂ : p ≠ 2) (hm : p ∣ m) :
    ∃ w : ℕ, (b + w ^ 2) % p = 0 ∧ w % p ≠ 0 := by
  have mm : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hm, by
      simp only [triples, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at habm
      omega⟩
  simp only [triples, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at habm
  rcases habm with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl, rfl, rfl⟩ := h
  all_goals
    first
    | rw [show Nat.primeFactors _ = ({2} : Finset ℕ) by decide +kernel] at mm
    | rw [show Nat.primeFactors _ = ({3, 2} : Finset ℕ) by decide +kernel] at mm
    | rw [show Nat.primeFactors _ = ({5, 3, 2} : Finset ℕ) by decide +kernel] at mm
    | rw [show Nat.primeFactors _ = ({5} : Finset ℕ) by decide +kernel] at mm
    | rw [show Nat.primeFactors _ = ({13, 5} : Finset ℕ) by decide +kernel] at mm
    | rw [show Nat.primeFactors _ = ({5, 2} : Finset ℕ) by decide +kernel] at mm
    | rw [show Nat.primeFactors _ = ({3} : Finset ℕ) by decide +kernel] at mm
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, hp₂, or_false] at mm
  all_goals
    have hpchoices : p = 3 ∨ p = 5 ∨ p = 13 := by omega
    rcases hpchoices with rfl | rfl | rfl
    all_goals norm_num at mm
    all_goals
      first
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
      | exact ⟨5, by decide, by decide⟩

private theorem coeffGcd {a b m : ℕ} (habm : (a, b, m) ∈ triples) : a.gcd b ∣ 2 := by
  simp only [triples, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at habm
  rcases habm with h|h|h|h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> decide

private theorem natCast_zero_iff {v p : ℕ} : (v : ZMod p) = 0 ↔ p ∣ v := by
  rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff_dvd]

private theorem startOdd {a b m p n : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (habm : (a, b, m) ∈ triples) :
    ∃ x y z w : ℤ,
      ((m : ℤ) * (a * x ^ 6 + y ^ 2) + b * z ^ 4 + w ^ 2) ≡ (m : ℤ) * n [ZMOD p] ∧
        (((m : ZMod p) ≠ 0 ∧ (y : ZMod p) ≠ 0) ∨ (w : ZMod p) ≠ 0) := by
  by_cases hm : (m : ZMod p) = 0
  · obtain ⟨w, hw, hwn⟩ := oddSeeds habm (Fact.out : p.Prime) hp (natCast_zero_iff.mp hm)
    have hw' : ((b + w ^ 2 : ℕ) : ZMod p) = 0 := natCast_zero_iff.mpr (Nat.dvd_of_mod_eq_zero hw)
    refine ⟨0, 0, 1, w, (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_, Or.inr ?_⟩
    · push_cast at *
      simpa [hm] using hw'
    · exact fun hz => hwn (Nat.dvd_iff_mod_eq_zero.mp (natCast_zero_iff.mp (by exact_mod_cast hz)))
  · have hab : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 := by
      by_contra hn
      push Not at hn
      have h := (Nat.dvd_gcd (natCast_zero_iff.mp hn.1) (natCast_zero_iff.mp hn.2)).trans (coeffGcd habm)
      exact hp ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left (Fact.out : p.Prime).ne_one)
    obtain ⟨x, z, ht⟩ : ∃ x z : ℤ,
        (m : ZMod p) * (n - a * (x : ZMod p) ^ 6) - b * (z : ZMod p) ^ 4 ≠ 0 := by
      by_cases hn : (n : ZMod p) = 0
      · rcases hab with ha|hb
        · exact ⟨1, 0, by simpa [hn] using mul_ne_zero hm ha⟩
        · exact ⟨0, 1, by simpa [hn] using hb⟩
      · exact ⟨0, 0, by simpa using mul_ne_zero hm hn⟩
    obtain ⟨yy, ww, hw, hne⟩ := weightedSquares hp hm ht
    obtain ⟨y, hy⟩ := ZMod.intCast_surjective yy
    obtain ⟨w, hw'⟩ := ZMod.intCast_surjective ww
    refine ⟨x, y, z, w, (ZMod.intCast_eq_intCast_iff _ _ _).mp ?_, ?_⟩
    · push_cast
      rw [hy, hw']
      linear_combination hw
    · rw [hy, hw']
      exact hne.imp (fun hy' => ⟨hm, hy'⟩) id


private def value (a b m : ℕ) (x y z w : ℤ) : ℤ :=
  m * (a * x ^ 6 + y ^ 2) + b * z ^ 4 + w ^ 2

private theorem oddPrimePow {a b m p n : ℕ} (h : (a, b, m) ∈ triples)
    (hp : p.Prime) (hp₂ : p ≠ 2) (j : ℕ) :
    ∃ x y z w : ℤ, value a b m x y z w ≡ (m : ℤ) * n [ZMOD (p : ℤ) ^ (j + 1)] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, y, z, w, he, hn⟩ := startOdd hp₂ (n := n) h
  rcases hn with ⟨hm, hy⟩|hw
  · let base : ℤ := m * (a * x ^ 6) + b * z ^ 4 + w ^ 2
    have hy' : (m : ℤ) * y ^ 2 ≡ (m : ℤ) * n - base [ZMOD p] := by
      have h' := he.sub_right base
      convert h' using 1
      dsimp [base]
      ring
    obtain ⟨v, hv, _⟩ := odd_lift hp₂ (by exact_mod_cast hm) hy hy' j
    refine ⟨x, v, z, w, ?_⟩
    convert hv.add_right base using 1 <;> simp only [value, base] <;> ring
  · let base : ℤ := m * (a * x ^ 6 + y ^ 2) + b * z ^ 4
    have hw' : 1 * w ^ 2 ≡ (m : ℤ) * n - base [ZMOD p] := by
      have h' := he.sub_right base
      convert h' using 1
      dsimp [base]
      ring
    obtain ⟨v, hv, _⟩ := odd_lift hp₂ (by simp : ((1 : ℤ) : ZMod p) ≠ 0) hw hw' j
    refine ⟨x, y, z, v, ?_⟩
    convert hv.add_right base using 1 <;> simp only [value, base] <;> ring

private theorem twoPrimePow {a b m n : ℕ} (h : (a, b, m) ∈ triples) (j : ℕ) :
    ∃ x y z w : ℤ, value a b m x y z w ≡ (m : ℤ) * n [ZMOD (2 : ℤ) ^ j] := by
  obtain ⟨x, y, z, h₀⟩ := twoSeeds h ⟨n % 8, by omega⟩
  have h₁ : m * n ≡ m * (a * x.val ^ 6 + y.val ^ 2) + b * z.val ^ 4 + 1 [MOD 8] :=
    ((Nat.mod_modEq n 8).mul_left m).symm.trans h₀
  let base : ℤ := m * (a * (x.val : ℤ) ^ 6 + (y.val : ℤ) ^ 2) + b * (z.val : ℤ) ^ 4
  have h₂ : 1 * (1 : ℤ) ^ 2 ≡ (m : ℤ) * n - base [ZMOD 8] := by
    have h' := (Int.natCast_modEq_iff.mpr h₁).symm.sub_right base
    push_cast at h'
    simpa [base] using h'
  obtain ⟨v, hv, _⟩ := two_lift (Int.ModEq.refl 1) (Int.ModEq.refl 1) h₂ j
  refine ⟨x.val, y.val, z.val, v, ?_⟩
  have hd : (2 : ℤ) ^ j ∣ 2 ^ (j + 3) := by rw [pow_add]; exact dvd_mul_right _ _
  convert (hv.of_dvd hd).add_right base using 1 <;> simp only [value, base] <;> ring

private theorem natAbs_pow_even (v : ℤ) {k : ℕ} (h : Even k) :
    (v.natAbs : ℤ) ^ k = v ^ k := by
  rw [Int.natCast_natAbs, h.pow_abs]

private theorem toNatural {a b m q n : ℕ} {x y z w : ℤ}
    (h : value a b m x y z w ≡ (m : ℤ) * n [ZMOD q]) :
    m * (a * x.natAbs ^ 6 + y.natAbs ^ 2) + b * z.natAbs ^ 4 + w.natAbs ^ 2 ≡
      m * n [MOD q] := by
  apply Int.natCast_modEq_iff.mp
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
  simpa only [value, natAbs_pow_even _ (by decide : Even 2), natAbs_pow_even _ (by decide : Even 4),
    natAbs_pow_even _ (by decide : Even 6)] using h

/-- The denominator-cleared equation of each of Sun's twelve forms admits
nonnegative solutions modulo every positive integer. -/
theorem solubleMod {a b m : ℕ} (h : (a, b, m) ∈ triples) (n q : ℕ) (hq : q ≠ 0) :
    ∃ x y z w : ℕ, m * (a * x ^ 6 + y ^ 2) + b * z ^ 4 + w ^ 2 ≡ m * n [MOD q] := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact (hq rfl).elim
  | prime_pow p j hp =>
    by_cases hp₂ : p = 2
    · subst p
      obtain ⟨x, y, z, w, hw⟩ := twoPrimePow (n := n) h j
      exact ⟨x.natAbs, y.natAbs, z.natAbs, w.natAbs, toNatural (by exact_mod_cast hw)⟩
    · cases j with
      | zero => exact ⟨0, 0, 0, 0, by simp [Nat.ModEq, Nat.mod_one]⟩
      | succ j =>
        obtain ⟨x, y, z, w, hw⟩ := oddPrimePow (n := n) h hp hp₂ j
        exact ⟨x.natAbs, y.natAbs, z.natAbs, w.natAbs, toNatural (by exact_mod_cast hw)⟩
  | coprime r s hr hs hc ir is =>
    obtain ⟨xr, yr, zr, wr, er⟩ := ir (by omega)
    obtain ⟨xs, ys, zs, ws, es⟩ := is (by omega)
    obtain ⟨x, hxr, hxs⟩ := Nat.chineseRemainder hc xr xs
    obtain ⟨y, hyr, hys⟩ := Nat.chineseRemainder hc yr ys
    obtain ⟨z, hzr, hzs⟩ := Nat.chineseRemainder hc zr zs
    obtain ⟨w, hwr, hws⟩ := Nat.chineseRemainder hc wr ws
    refine ⟨x, y, z, w, (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨?_, ?_⟩⟩
    · exact ((((hxr.pow 6).mul_left a).add (hyr.pow 2)).mul_left m |>.add
        ((hzr.pow 4).mul_left b) |>.add (hwr.pow 2)).trans er
    · exact ((((hxs.pow 6).mul_left a).add (hys.pow 2)).mul_left m |>.add
        ((hzs.pow 4).mul_left b) |>.add (hws.pow 2)).trans es


/-- Every residue class is represented with an integral quotient. -/
theorem solubleModExact {a b m : ℕ} (h : (a, b, m) ∈ triples) (n q : ℕ) (hq : q ≠ 0) :
    ∃ x y z w : ℕ, m ∣ b * z ^ 4 + w ^ 2 ∧
      a * x ^ 6 + y ^ 2 + (b * z ^ 4 + w ^ 2) / m ≡ n [MOD q] := by
  have hm : m ≠ 0 := by
    simp only [triples, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
    omega
  obtain ⟨x, y, z, w, hw⟩ := solubleMod h n (m * q) (mul_ne_zero hm hq)
  have hd : m ∣ b * z ^ 4 + w ^ 2 := by
    apply (Nat.dvd_add_right (dvd_mul_right m (a * x ^ 6 + y ^ 2))).mp
    rw [← add_assoc]
    exact (hw.dvd_iff (dvd_mul_right m q)).mpr (dvd_mul_right m n)
  refine ⟨x, y, z, w, hd, Nat.ModEq.mul_left_cancel' hm ?_⟩
  simpa only [mul_add, Nat.mul_div_cancel' hd, add_assoc] using hw

end SunTwelve
