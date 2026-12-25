import Mathlib

namespace SunTwelveFinite

abbrev Represents (a b m n : ℕ) : Prop :=
  ∃ x y z w : ℕ, m * n = m * (a * x ^ 6 + y ^ 2) + b * z ^ 4 + w ^ 2

def shiftUnion (base : ℕ) (offsets : List ℕ) : ℕ :=
  offsets.foldl (fun acc u => acc ||| (base <<< u)) 0

/-- Every set bit in a union of shifts comes from one of the given offsets. -/
theorem shiftUnion_sound {base : ℕ} {offsets : List ℕ} {n : ℕ}
    (h : (shiftUnion base offsets).testBit n = true) :
    ∃ u ∈ offsets, ∃ j, base.testBit j = true ∧ n = j + u := by
  let Q := fun (offsets : List ℕ) (i : ℕ) =>
    ∃ u ∈ offsets, ∃ j, base.testBit j = true ∧ i = j + u
  have step (us : List ℕ) (acc : ℕ)
      (ha : ∀ i, acc.testBit i = true → Q offsets i) (hs : ∀ u ∈ us, u ∈ offsets) :
      ∀ i, (us.foldl (fun t u => t ||| (base <<< u)) acc).testBit i = true → Q offsets i := by
    induction us generalizing acc with
    | nil => exact ha
    | cons u us ih =>
      apply ih
      · intro i hi
        simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_iff] at hi
        rcases hi with hi | ⟨hu, hb⟩
        · exact ha _ hi
        · exact ⟨u, hs u (by simp), i - u, hb, by omega⟩
      · exact fun v hv => hs v (List.mem_cons_of_mem _ hv)
  exact step offsets 0 (by simp) (fun _ => id) n h

def left (a nX nY : ℕ) : ℕ :=
  shiftUnion (shiftUnion 1 ((List.range nY).map fun y => y ^ 2))
    ((List.range nX).map fun x => a * x ^ 6)

def quotientOffsets (b m : ℕ) (rows : List (ℕ × ℕ)) : List ℕ :=
  rows.filterMap fun (z, w) =>
    let t := b * z ^ 4 + w ^ 2
    if t % m = 0 then some (t / m) else none

def verifiedBits (a b m nX nY : ℕ) (rows : List (ℕ × ℕ)) : ℕ :=
  shiftUnion (left a nX nY) (quotientOffsets b m rows)

theorem certify (a b m nX nY limit : ℕ) (rows : List (ℕ × ℕ))
    (h : verifiedBits a b m nX nY rows &&& (2 ^ limit - 1) = 2 ^ limit - 1) :
    ∀ n < limit, Represents a b m n := by
  intro n hn
  have hb := congrArg (fun v : ℕ => v.testBit n) h
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hn, Bool.and_true] at hb
  obtain ⟨q, hq, j, hj, rfl⟩ := shiftUnion_sound hb
  obtain ⟨ax, hx, y2, hy, rfl⟩ := shiftUnion_sound hj
  obtain ⟨by2, hby, i, hi, rfl⟩ := shiftUnion_sound hy
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
  subst i
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hby
  obtain ⟨⟨z, w⟩, _, hpair⟩ := List.mem_filterMap.mp hq
  dsimp only at hpair
  split at hpair <;> rename_i hd
  · obtain rfl := Option.some.inj hpair
    refine ⟨x, y, z, w, ?_⟩
    rw [mul_add m _ ((b * z ^ 4 + w ^ 2) / m),
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
    ring
  · contradiction

theorem scale {a b m n : ℕ} (h : Represents a b m n) (t : ℕ) :
    Represents a b m (n * t ^ 12) := by
  obtain ⟨x, y, z, w, h⟩ := h
  exact ⟨x * t ^ 2, y * t ^ 6, z * t ^ 3, w * t ^ 6, by rw [← mul_assoc, h]; ring⟩

end SunTwelveFinite
