import FormalConjectures.OEIS.«261307»

/-!
# Finite verification of OEIS A261307

For every index 2 < n ≤ 10^24 at which a(n) = 0, the number 7n+6 is prime.
The same interval satisfies hypothesis H2 of the first Left to Solve reduction.
The two theorems are at the end of this file.

Along consecutive unit decrements, x = a(n) and n change while 7(n+x)+6
stays fixed. Its prime factors certify how many terms to skip. At each zero,
the next value is 7n+6. Lucas certificates prove primality for the larger
factors and restart values.

Source: https://oeis.org/A261307
Formal Conjectures revision: 9097e2f90e66
Credit: @Guria
-/

namespace CountdownSkip

open OeisA261307

theorem positive_step {n : ℕ} (hn : 0 < n) (hx : 0 < a n) :
    a (n+1) = a n - (a n).gcd (7*n+6) := by
  cases n with
  | zero => omega
  | succ n =>
    change Int.natAbs ((a (n+1) : ℤ) - ((a (n+1)).gcd (7*(n+1)+6) : ℕ)) = _
    rw [← Int.ofNat_sub (Nat.gcd_le_left _ hx)]
    rfl

theorem unit_gcd {x b j t : ℕ} (jt : j < t) (tx : t ≤ x)
    (ht : ∀ p : ℕ, p.Prime → p ∣ b → t ≤ x % p) :
    (x-j).gcd b = 1 := by
  by_contra h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  obtain ⟨hpx, hpb⟩ := Nat.dvd_gcd_iff.mp hd
  have split : x = x - j + j := by omega
  have hjp : j < p := lt_of_lt_of_le jt ((ht p hp hpb).trans (Nat.mod_lt _ hp.pos).le)
  have hm : x % p = j := by
    conv_lhs => rw [split, Nat.add_mod, Nat.mod_eq_zero_of_dvd hpx, Nat.mod_eq_of_lt hjp]
    simp [Nat.mod_eq_of_lt hjp]
  have := ht p hp hpb
  omega

theorem skip {n x t : ℕ} (hn : 0 < n) (hx : a n = x) (tx : t ≤ x)
    (ht : ∀ p : ℕ, p.Prime → p ∣ 7*(n+x)+6 → t ≤ x % p) :
    ∀ j ≤ t, a (n+j) = x-j := by
  intro j
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have pos : 0 < a (n+j) := by omega
    rw [← Nat.add_assoc, positive_step (by omega) pos, hprev]
    have heq : (x-j).gcd (7*(n+j)+6) = (x-j).gcd (7*(n+x)+6) := by
      rw [show 7*(n+x)+6 = (7*(n+j)+6)+7*(x-j) by omega, Nat.gcd_add_mul_right_right]
    rw [heq, unit_gcd (by omega : j < t) tx ht]
    omega


inductive Factorization : ℕ → List ℕ → Prop
  | one : Factorization 1 []
  | mul {p b : ℕ} {L : List ℕ} : p.Prime → Factorization b L → Factorization (p*b) (p::L)

lemma Factorization.covers {b p : ℕ} {L : List ℕ} (hf : Factorization b L)
    (hp : p.Prime) (hd : p ∣ b) : p ∈ L := by
  induction hf with
  | one => exact (hp.not_dvd_one hd).elim
  | mul hq _ ih =>
    rcases hp.dvd_mul.mp hd with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih h))

def GoodAt (n x : ℕ) : Prop :=
  let g := Nat.gcd x (7*n+6)
  let b := 7*(n+1+(x-g))+6
  1 < g → g < x → ¬ b.Prime → x < 2*b.minFac → b.minFac ≤ x-g

structure Certified (n x : ℕ) : Prop where
  value : a n = x
  checked : ∀ k, 2 < k → k < n → GoodAt k (a k)
  zeros : ∀ k, 2 < k → k < n → a k = 0 → Nat.Prime (7*k+6)

theorem start : Certified 1 1 := ⟨rfl, by omega, by omega⟩

theorem skip_cert {n x t : ℕ} {L : List ℕ} (state : Certified n x) (hn : 0 < n)
    (tx : t ≤ x) (hf : Factorization (7*(n+x)+6) L)
    (hL : L.all (fun p => decide (t ≤ x % p)) = true) :
    Certified (n+t) (x-t) := by
  have hs (p : ℕ) (hp : p.Prime) (hd : p ∣ 7*(n+x)+6) : t ≤ x % p := by
    simpa using List.all_eq_true.mp hL p (hf.covers hp hd)
  have run := skip hn state.1 tx hs
  refine ⟨run _ le_rfl, ?_, ?_⟩
  case refine_2 =>
    intro k hk hkn hzero
    by_cases prev : k < n
    · exact state.zeros _ hk prev hzero
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt prev)
    have hv := run j (by omega)
    omega
  intro k hk hkn
  by_cases hprev : k < n
  · exact state.2 _ hk hprev
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hprev)
  have hj : j < t := by omega
  have gx : (x-j).gcd (7*(n+j)+6) = 1 := by
    have eq : 7*(n+x)+6 = (7*(n+j)+6)+7*(x-j) := by omega
    have h := unit_gcd hj tx hs
    rwa [eq, Nat.gcd_add_mul_right_right] at h
  rw [run _ hj.le]
  intro hg
  change 1 < (x-j).gcd (7*(n+j)+6) at hg
  omega

theorem jump_cert {n x : ℕ} (state : Certified n x) (hn : 0 < n) (hx : 0 < x)
    (hbound : let r := x-x.gcd (7*n+6); r = 0 ∨ 7*(n+1+r)+6 ≤ r^2) :
    Certified (n+1) (x-x.gcd (7*n+6)) := by
  refine ⟨by rw [positive_step hn (state.1 ▸ hx), state.1], ?_, ?_⟩
  case refine_2 =>
    intro k hk hkn hzero
    by_cases prev : k < n
    · exact state.zeros _ hk prev hzero
    have : k = n := by omega
    subst k
    have := state.value
    omega
  intro k hk hkn
  by_cases h : k < n
  · exact state.2 _ hk h
  have : k = n := by omega
  subst k
  rw [state.1]
  intro hg hproper hcomp _
  rcases hbound with h | h
  · change x.gcd (7*n+6) < x at hproper
    omega
  · have hsq := Nat.minFac_sq_le_self (by omega) hcomp
    exact Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0) |>.mp (hsq.trans h)

theorem restart_cert {n : ℕ} (state : Certified n 0) (hn : 0 < n)
    (hp : 2 < n → Nat.Prime (7*n+6)) :
    Certified (n+1) (7*n+6) := by
  refine ⟨?_, ?_, ?_⟩
  case refine_3 =>
    intro k hk hkn hzero
    by_cases prev : k < n
    · exact state.zeros _ hk prev hzero
    have : k = n := by omega
    exact this ▸ hp (by omega)
  · cases n with
    | zero => omega
    | succ n =>
      change Int.natAbs ((a (n+1) : ℤ) - ((a (n+1)).gcd (7*(n+1)+6) : ℕ)) = _
      rw [state.1, Nat.gcd_zero_left]
      change Int.natAbs (-(Int.ofNat (7*(n+1)+6))) = _
      rw [Int.natAbs_neg]
      rfl
  · intro k hk hkn
    by_cases h : k < n
    · exact state.2 _ hk h
    have : k = n := by omega
    subst k
    rw [state.1]
    intro _ himp
    exact (Nat.not_lt_zero _ himp).elim

theorem prime_2 : Nat.Prime 2 := by norm_num

theorem prime_5 : Nat.Prime 5 := by norm_num

theorem state_1 : Certified 2 0 :=
  skip_cert (n := 1) (x := 1) (t := 1) start (by decide) (by decide) (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 Factorization.one))) (by decide)

theorem state_2 : Certified 3 20 :=
  restart_cert (n := 2) state_1 (by decide) (by omega)

theorem prime_167 : Nat.Prime 167 := by norm_num

theorem state_3 : Certified 23 0 :=
  skip_cert (n := 3) (x := 20) (t := 20) state_2 (by decide) (by decide) (Factorization.mul prime_167 Factorization.one) (by decide)

theorem state_4 : Certified 24 167 :=
  restart_cert (n := 23) state_3 (by decide) (fun _ => prime_167)

theorem prime_17 : Nat.Prime 17 := by norm_num

theorem prime_79 : Nat.Prime 79 := by norm_num

theorem state_5 : Certified 33 158 :=
  skip_cert (n := 24) (x := 167) (t := 9) state_4 (by decide) (by decide) (Factorization.mul prime_17 (Factorization.mul prime_79 Factorization.one)) (by decide)

theorem state_6 : Certified 34 79 :=
  jump_cert (n := 33) (x := 158) state_5 (by decide) (by decide) (by decide)

theorem prime_797 : Nat.Prime 797 := by norm_num

theorem state_7 : Certified 113 0 :=
  skip_cert (n := 34) (x := 79) (t := 79) state_6 (by decide) (by decide) (Factorization.mul prime_797 Factorization.one) (by decide)

theorem state_8 : Certified 114 797 :=
  restart_cert (n := 113) state_7 (by decide) (fun _ => prime_797)

theorem prime_491 : Nat.Prime 491 := by norm_num

theorem prime_13 : Nat.Prime 13 := by norm_num

theorem state_9 : Certified 118 793 :=
  skip_cert (n := 114) (x := 797) (t := 4) state_8 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_491 Factorization.one)) (by decide)

theorem state_10 : Certified 119 780 :=
  jump_cert (n := 118) (x := 793) state_9 (by decide) (by decide) (by decide)

theorem prime_47 : Nat.Prime 47 := by norm_num

theorem prime_67 : Nat.Prime 67 := by norm_num

theorem prime_6299 : Nat.Prime 6299 := by
  apply lucas_primality 6299 (2 : ZMod 6299)
  · change (2 : ZMod 6299)^6298 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6299-1) [2, 47, 67] := (Factorization.mul prime_2 (Factorization.mul prime_47 (Factorization.mul prime_67 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 47 ∨ q = 67 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 6299)^3149 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6299)^134 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6299)^94 ≠ 1
      reduce_mod_char; decide


theorem state_11 : Certified 899 0 :=
  skip_cert (n := 119) (x := 780) (t := 780) state_10 (by decide) (by decide) (Factorization.mul prime_6299 Factorization.one) (by decide)

theorem state_12 : Certified 900 6299 :=
  restart_cert (n := 899) state_11 (by decide) (fun _ => prime_6299)

theorem prime_499 : Nat.Prime 499 := by norm_num

theorem prime_101 : Nat.Prime 101 := by norm_num

theorem state_13 : Certified 937 6262 :=
  skip_cert (n := 900) (x := 6299) (t := 37) state_12 (by decide) (by decide) (Factorization.mul prime_101 (Factorization.mul prime_499 Factorization.one)) (by decide)

theorem state_14 : Certified 938 6161 :=
  jump_cert (n := 937) (x := 6262) state_13 (by decide) (by decide) (by decide)

theorem prime_3823 : Nat.Prime 3823 := by norm_num

theorem state_15 : Certified 950 6149 :=
  skip_cert (n := 938) (x := 6161) (t := 12) state_14 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_3823 Factorization.one)) (by decide)

theorem state_16 : Certified 951 6136 :=
  jump_cert (n := 950) (x := 6149) state_15 (by decide) (by decide) (by decide)

theorem prime_11 : Nat.Prime 11 := by norm_num

theorem prime_41 : Nat.Prime 41 := by norm_num

theorem prime_9923 : Nat.Prime 9923 := by
  apply lucas_primality 9923 (2 : ZMod 9923)
  · change (2 : ZMod 9923)^9922 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9923-1) [2, 11, 11, 41] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_41 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 41 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 9923)^4961 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9923)^902 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9923)^242 ≠ 1
      reduce_mod_char; decide


theorem state_17 : Certified 952 6135 :=
  skip_cert (n := 951) (x := 6136) (t := 1) state_16 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_9923 Factorization.one)) (by decide)

theorem state_18 : Certified 953 6130 :=
  jump_cert (n := 952) (x := 6135) state_17 (by decide) (by decide) (by decide)

theorem prime_1033 : Nat.Prime 1033 := by norm_num

theorem prime_16529 : Nat.Prime 16529 := by
  apply lucas_primality 16529 (3 : ZMod 16529)
  · change (3 : ZMod 16529)^16528 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16529-1) [2, 2, 2, 2, 1033] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1033 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1033 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 16529)^8264 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16529)^16 ≠ 1
      reduce_mod_char; decide


theorem prime_3 : Nat.Prime 3 := by norm_num

theorem state_19 : Certified 954 6129 :=
  skip_cert (n := 953) (x := 6130) (t := 1) state_18 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_16529 Factorization.one)) (by decide)

theorem state_20 : Certified 955 6126 :=
  jump_cert (n := 954) (x := 6129) state_19 (by decide) (by decide) (by decide)

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem prime_557 : Nat.Prime 557 := by norm_num

theorem state_21 : Certified 1029 6052 :=
  skip_cert (n := 955) (x := 6126) (t := 74) state_20 (by decide) (by decide) (Factorization.mul prime_89 (Factorization.mul prime_557 Factorization.one)) (by decide)

theorem state_22 : Certified 1030 5963 :=
  jump_cert (n := 1029) (x := 6052) state_21 (by decide) (by decide) (by decide)

theorem prime_199 : Nat.Prime 199 := by norm_num

theorem prime_16319 : Nat.Prime 16319 := by
  apply lucas_primality 16319 (7 : ZMod 16319)
  · change (7 : ZMod 16319)^16318 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16319-1) [2, 41, 199] := (Factorization.mul prime_2 (Factorization.mul prime_41 (Factorization.mul prime_199 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 41 ∨ q = 199 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 16319)^8159 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 16319)^398 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 16319)^82 ≠ 1
      reduce_mod_char; decide


theorem state_23 : Certified 1032 5961 :=
  skip_cert (n := 1030) (x := 5963) (t := 2) state_22 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_16319 Factorization.one)) (by decide)

theorem state_24 : Certified 1033 5958 :=
  jump_cert (n := 1032) (x := 5961) state_23 (by decide) (by decide) (by decide)

theorem prime_2879 : Nat.Prime 2879 := by norm_num

theorem state_25 : Certified 1041 5950 :=
  skip_cert (n := 1033) (x := 5958) (t := 8) state_24 (by decide) (by decide) (Factorization.mul prime_17 (Factorization.mul prime_2879 Factorization.one)) (by decide)

theorem state_26 : Certified 1042 5933 :=
  jump_cert (n := 1041) (x := 5950) state_25 (by decide) (by decide) (by decide)

theorem prime_397 : Nat.Prime 397 := by norm_num

theorem state_27 : Certified 1044 5931 :=
  skip_cert (n := 1042) (x := 5933) (t := 2) state_26 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_41 (Factorization.mul prime_397 Factorization.one))) (by decide)

theorem state_28 : Certified 1045 5928 :=
  jump_cert (n := 1044) (x := 5931) state_27 (by decide) (by decide) (by decide)

theorem prime_113 : Nat.Prime 113 := by norm_num

theorem prime_48817 : Nat.Prime 48817 := by
  apply lucas_primality 48817 (5 : ZMod 48817)
  · change (5 : ZMod 48817)^48816 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (48817-1) [2, 2, 2, 2, 3, 3, 3, 113] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_113 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 113 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 48817)^24408 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 48817)^16272 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 48817)^432 ≠ 1
      reduce_mod_char; decide


theorem state_29 : Certified 6973 0 :=
  skip_cert (n := 1045) (x := 5928) (t := 5928) state_28 (by decide) (by decide) (Factorization.mul prime_48817 Factorization.one) (by decide)

theorem state_30 : Certified 6974 48817 :=
  restart_cert (n := 6973) state_29 (by decide) (fun _ => prime_48817)

theorem prime_29 : Nat.Prime 29 := by norm_num

theorem state_31 : Certified 6975 48816 :=
  skip_cert (n := 6974) (x := 48817) (t := 1) state_30 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_29 (Factorization.mul prime_67 (Factorization.mul prime_67 Factorization.one)))) (by decide)

theorem state_32 : Certified 6976 48813 :=
  jump_cert (n := 6975) (x := 48816) state_31 (by decide) (by decide) (by decide)

theorem prime_2621 : Nat.Prime 2621 := by norm_num

theorem prime_149 : Nat.Prime 149 := by norm_num

theorem state_33 : Certified 7066 48723 :=
  skip_cert (n := 6976) (x := 48813) (t := 90) state_32 (by decide) (by decide) (Factorization.mul prime_149 (Factorization.mul prime_2621 Factorization.one)) (by decide)

theorem state_34 : Certified 7067 48574 :=
  jump_cert (n := 7066) (x := 48723) state_33 (by decide) (by decide) (by decide)

theorem prime_3329 : Nat.Prime 3329 := by norm_num

theorem state_35 : Certified 7068 48573 :=
  skip_cert (n := 7067) (x := 48574) (t := 1) state_34 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_3329 Factorization.one)))) (by decide)

theorem state_36 : Certified 7069 48564 :=
  jump_cert (n := 7068) (x := 48573) state_35 (by decide) (by decide) (by decide)

theorem prime_23 : Nat.Prime 23 := by norm_num

theorem prime_83 : Nat.Prime 83 := by norm_num

theorem prime_389437 : Nat.Prime 389437 := by
  apply lucas_primality 389437 (5 : ZMod 389437)
  · change (5 : ZMod 389437)^389436 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (389437-1) [2, 2, 3, 17, 23, 83] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_23 (Factorization.mul prime_83 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 23 ∨ q = 83 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 389437)^194718 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 389437)^129812 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 389437)^22908 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 389437)^16932 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 389437)^4692 ≠ 1
      reduce_mod_char; decide


theorem state_37 : Certified 55633 0 :=
  skip_cert (n := 7069) (x := 48564) (t := 48564) state_36 (by decide) (by decide) (Factorization.mul prime_389437 Factorization.one) (by decide)

theorem state_38 : Certified 55634 389437 :=
  restart_cert (n := 55633) state_37 (by decide) (fun _ => prime_389437)

theorem prime_641 : Nat.Prime 641 := by norm_num

theorem prime_12821 : Nat.Prime 12821 := by
  apply lucas_primality 12821 (2 : ZMod 12821)
  · change (2 : ZMod 12821)^12820 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12821-1) [2, 2, 5, 641] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_641 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 641 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 12821)^6410 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12821)^2564 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12821)^20 ≠ 1
      reduce_mod_char; decide


theorem state_39 : Certified 55635 389436 :=
  skip_cert (n := 55634) (x := 389437) (t := 1) state_38 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_12821 Factorization.one)))))) (by decide)

theorem state_40 : Certified 55636 389433 :=
  jump_cert (n := 55635) (x := 389436) state_39 (by decide) (by decide) (by decide)

theorem prime_2549 : Nat.Prime 2549 := by norm_num

theorem prime_5099 : Nat.Prime 5099 := by
  apply lucas_primality 5099 (2 : ZMod 5099)
  · change (2 : ZMod 5099)^5098 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5099-1) [2, 2549] := (Factorization.mul prime_2 (Factorization.mul prime_2549 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2549 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 5099)^2549 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5099)^2 ≠ 1
      reduce_mod_char; decide


theorem state_41 : Certified 55641 389428 :=
  skip_cert (n := 55636) (x := 389433) (t := 5) state_40 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_47 (Factorization.mul prime_5099 Factorization.one))) (by decide)

theorem state_42 : Certified 55642 389415 :=
  jump_cert (n := 55641) (x := 389428) state_41 (by decide) (by decide) (by decide)

theorem state_43 : Certified 55643 389410 :=
  jump_cert (n := 55642) (x := 389415) state_42 (by decide) (by decide) (by decide)

theorem prime_59 : Nat.Prime 59 := by norm_num

theorem prime_7 : Nat.Prime 7 := by norm_num

theorem prime_419 : Nat.Prime 419 := by norm_num

theorem prime_5867 : Nat.Prime 5867 := by
  apply lucas_primality 5867 (5 : ZMod 5867)
  · change (5 : ZMod 5867)^5866 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5867-1) [2, 7, 419] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_419 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 419 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 5867)^2933 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5867)^838 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5867)^14 ≠ 1
      reduce_mod_char; decide


theorem state_44 : Certified 55644 389409 :=
  skip_cert (n := 55643) (x := 389410) (t := 1) state_43 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_59 (Factorization.mul prime_5867 Factorization.one)))) (by decide)

theorem state_45 : Certified 55645 389406 :=
  jump_cert (n := 55644) (x := 389409) state_44 (by decide) (by decide) (by decide)

theorem prime_37 : Nat.Prime 37 := by norm_num

theorem prime_877 : Nat.Prime 877 := by norm_num

theorem prime_14033 : Nat.Prime 14033 := by
  apply lucas_primality 14033 (3 : ZMod 14033)
  · change (3 : ZMod 14033)^14032 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14033-1) [2, 2, 2, 2, 877] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_877 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 877 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 14033)^7016 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 14033)^16 ≠ 1
      reduce_mod_char; decide


theorem prime_84199 : Nat.Prime 84199 := by
  apply lucas_primality 84199 (11 : ZMod 84199)
  · change (11 : ZMod 84199)^84198 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (84199-1) [2, 3, 14033] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_14033 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 14033 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (11 : ZMod 84199)^42099 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 84199)^28066 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 84199)^6 ≠ 1
      reduce_mod_char; decide


theorem state_46 : Certified 55663 389388 :=
  skip_cert (n := 55645) (x := 389406) (t := 18) state_45 (by decide) (by decide) (Factorization.mul prime_37 (Factorization.mul prime_84199 Factorization.one)) (by decide)

theorem state_47 : Certified 55664 389351 :=
  jump_cert (n := 55663) (x := 389388) state_46 (by decide) (by decide) (by decide)

theorem prime_433 : Nat.Prime 433 := by norm_num

theorem prime_28579 : Nat.Prime 28579 := by
  apply lucas_primality 28579 (2 : ZMod 28579)
  · change (2 : ZMod 28579)^28578 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (28579-1) [2, 3, 11, 433] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_433 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 433 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 28579)^14289 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28579)^9526 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28579)^2598 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28579)^66 ≠ 1
      reduce_mod_char; decide


theorem prime_109 : Nat.Prime 109 := by norm_num

theorem state_48 : Certified 55667 389348 :=
  skip_cert (n := 55664) (x := 389351) (t := 3) state_47 (by decide) (by decide) (Factorization.mul prime_109 (Factorization.mul prime_28579 Factorization.one)) (by decide)

theorem state_49 : Certified 55668 389239 :=
  jump_cert (n := 55667) (x := 389348) state_48 (by decide) (by decide) (by decide)

theorem prime_61 : Nat.Prime 61 := by norm_num

theorem prime_1021 : Nat.Prime 1021 := by norm_num

theorem prime_10211 : Nat.Prime 10211 := by
  apply lucas_primality 10211 (6 : ZMod 10211)
  · change (6 : ZMod 10211)^10210 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10211-1) [2, 5, 1021] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_1021 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 1021 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 10211)^5105 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 10211)^2042 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 10211)^10 ≠ 1
      reduce_mod_char; decide


theorem state_50 : Certified 55672 389235 :=
  skip_cert (n := 55668) (x := 389239) (t := 4) state_49 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_61 (Factorization.mul prime_10211 Factorization.one))) (by decide)

theorem state_51 : Certified 55673 389230 :=
  jump_cert (n := 55672) (x := 389235) state_50 (by decide) (by decide) (by decide)

theorem prime_28057 : Nat.Prime 28057 := by
  apply lucas_primality 28057 (5 : ZMod 28057)
  · change (5 : ZMod 28057)^28056 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (28057-1) [2, 2, 2, 3, 7, 167] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_167 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 167 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 28057)^14028 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 28057)^9352 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 28057)^4008 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 28057)^168 ≠ 1
      reduce_mod_char; decide


theorem state_52 : Certified 55674 389229 :=
  skip_cert (n := 55673) (x := 389230) (t := 1) state_51 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_37 (Factorization.mul prime_28057 Factorization.one))) (by decide)

theorem state_53 : Certified 55675 389226 :=
  jump_cert (n := 55674) (x := 389229) state_52 (by decide) (by decide) (by decide)

theorem prime_129763 : Nat.Prime 129763 := by
  apply lucas_primality 129763 (5 : ZMod 129763)
  · change (5 : ZMod 129763)^129762 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (129763-1) [2, 3, 3, 3, 3, 3, 3, 89] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_89 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 89 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 129763)^64881 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 129763)^43254 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 129763)^1458 ≠ 1
      reduce_mod_char; decide


theorem prime_3114313 : Nat.Prime 3114313 := by
  apply lucas_primality 3114313 (5 : ZMod 3114313)
  · change (5 : ZMod 3114313)^3114312 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3114313-1) [2, 2, 2, 3, 129763] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_129763 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 129763 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 3114313)^1557156 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3114313)^1038104 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3114313)^24 ≠ 1
      reduce_mod_char; decide


theorem state_54 : Certified 444901 0 :=
  skip_cert (n := 55675) (x := 389226) (t := 389226) state_53 (by decide) (by decide) (Factorization.mul prime_3114313 Factorization.one) (by decide)

theorem state_55 : Certified 444902 3114313 :=
  restart_cert (n := 444901) state_54 (by decide) (fun _ => prime_3114313)

theorem prime_269 : Nat.Prime 269 := by norm_num

theorem prime_251 : Nat.Prime 251 := by norm_num

theorem state_56 : Certified 444903 3114312 :=
  skip_cert (n := 444902) (x := 3114313) (t := 1) state_55 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_41 (Factorization.mul prime_251 (Factorization.mul prime_269 Factorization.one))))) (by decide)

theorem state_57 : Certified 444904 3114309 :=
  jump_cert (n := 444903) (x := 3114312) state_56 (by decide) (by decide) (by decide)

theorem prime_131 : Nat.Prime 131 := by norm_num

theorem prime_53 : Nat.Prime 53 := by norm_num

theorem prime_8269 : Nat.Prime 8269 := by
  apply lucas_primality 8269 (2 : ZMod 8269)
  · change (2 : ZMod 8269)^8268 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8269-1) [2, 2, 3, 13, 53] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_53 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 53 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 8269)^4134 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8269)^2756 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8269)^636 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8269)^156 ≠ 1
      reduce_mod_char; decide


theorem state_58 : Certified 444921 3114292 :=
  skip_cert (n := 444904) (x := 3114309) (t := 17) state_57 (by decide) (by decide) (Factorization.mul prime_23 (Factorization.mul prime_131 (Factorization.mul prime_8269 Factorization.one))) (by decide)

theorem state_59 : Certified 444922 3114269 :=
  jump_cert (n := 444921) (x := 3114292) state_58 (by decide) (by decide) (by decide)

theorem prime_457 : Nat.Prime 457 := by norm_num

theorem prime_70379 : Nat.Prime 70379 := by
  apply lucas_primality 70379 (6 : ZMod 70379)
  · change (6 : ZMod 70379)^70378 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (70379-1) [2, 7, 11, 457] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_457 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 457 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 70379)^35189 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 70379)^10054 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 70379)^6398 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 70379)^154 ≠ 1
      reduce_mod_char; decide


theorem prime_140759 : Nat.Prime 140759 := by
  apply lucas_primality 140759 (11 : ZMod 140759)
  · change (11 : ZMod 140759)^140758 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (140759-1) [2, 70379] := (Factorization.mul prime_2 (Factorization.mul prime_70379 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 70379 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (11 : ZMod 140759)^70379 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 140759)^2 ≠ 1
      reduce_mod_char; decide


theorem state_60 : Certified 444924 3114267 :=
  skip_cert (n := 444922) (x := 3114269) (t := 2) state_59 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_59 (Factorization.mul prime_140759 Factorization.one))) (by decide)

theorem state_61 : Certified 444925 3114264 :=
  jump_cert (n := 444924) (x := 3114267) state_60 (by decide) (by decide) (by decide)

theorem prime_43 : Nat.Prime 43 := by norm_num

theorem prime_823 : Nat.Prime 823 := by norm_num

theorem prime_52673 : Nat.Prime 52673 := by
  apply lucas_primality 52673 (3 : ZMod 52673)
  · change (3 : ZMod 52673)^52672 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (52673-1) [2, 2, 2, 2, 2, 2, 823] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_823 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 823 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 52673)^26336 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 52673)^64 ≠ 1
      reduce_mod_char; decide


theorem state_62 : Certified 444935 3114254 :=
  skip_cert (n := 444925) (x := 3114264) (t := 10) state_61 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_43 (Factorization.mul prime_52673 Factorization.one))) (by decide)

theorem state_63 : Certified 444936 3114243 :=
  jump_cert (n := 444935) (x := 3114254) state_62 (by decide) (by decide) (by decide)

theorem state_64 : Certified 444937 3114234 :=
  jump_cert (n := 444936) (x := 3114243) state_63 (by decide) (by decide) (by decide)

theorem prime_163 : Nat.Prime 163 := by norm_num

theorem prime_10433 : Nat.Prime 10433 := by
  apply lucas_primality 10433 (3 : ZMod 10433)
  · change (3 : ZMod 10433)^10432 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10433-1) [2, 2, 2, 2, 2, 2, 163] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_163 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 163 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 10433)^5216 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10433)^64 ≠ 1
      reduce_mod_char; decide


theorem prime_125197 : Nat.Prime 125197 := by
  apply lucas_primality 125197 (2 : ZMod 125197)
  · change (2 : ZMod 125197)^125196 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (125197-1) [2, 2, 3, 10433] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_10433 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 10433 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 125197)^62598 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 125197)^41732 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 125197)^12 ≠ 1
      reduce_mod_char; decide


theorem state_65 : Certified 445020 3114151 :=
  skip_cert (n := 444937) (x := 3114234) (t := 83) state_64 (by decide) (by decide) (Factorization.mul prime_199 (Factorization.mul prime_125197 Factorization.one)) (by decide)

theorem state_66 : Certified 445021 3113952 :=
  jump_cert (n := 445020) (x := 3114151) state_65 (by decide) (by decide) (by decide)

theorem prime_6323 : Nat.Prime 6323 := by
  apply lucas_primality 6323 (2 : ZMod 6323)
  · change (2 : ZMod 6323)^6322 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6323-1) [2, 29, 109] := (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_109 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 6323)^3161 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6323)^218 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6323)^58 ≠ 1
      reduce_mod_char; decide


theorem prime_126461 : Nat.Prime 126461 := by
  apply lucas_primality 126461 (2 : ZMod 126461)
  · change (2 : ZMod 126461)^126460 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (126461-1) [2, 2, 5, 6323] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_6323 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 6323 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 126461)^63230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 126461)^25292 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 126461)^20 ≠ 1
      reduce_mod_char; decide


theorem prime_197 : Nat.Prime 197 := by norm_num

theorem state_67 : Certified 445191 3113782 :=
  skip_cert (n := 445021) (x := 3113952) (t := 170) state_66 (by decide) (by decide) (Factorization.mul prime_197 (Factorization.mul prime_126461 Factorization.one)) (by decide)

theorem state_68 : Certified 445192 3113585 :=
  jump_cert (n := 445191) (x := 3113782) state_67 (by decide) (by decide) (by decide)

theorem state_69 : Certified 445193 3113580 :=
  jump_cert (n := 445192) (x := 3113585) state_68 (by decide) (by decide) (by decide)

theorem prime_569 : Nat.Prime 569 := by norm_num

theorem prime_62591 : Nat.Prime 62591 := by
  apply lucas_primality 62591 (7 : ZMod 62591)
  · change (7 : ZMod 62591)^62590 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (62591-1) [2, 5, 11, 569] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_569 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 569 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 62591)^31295 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 62591)^12518 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 62591)^5690 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 62591)^110 ≠ 1
      reduce_mod_char; decide


theorem prime_125183 : Nat.Prime 125183 := by
  apply lucas_primality 125183 (5 : ZMod 125183)
  · change (5 : ZMod 125183)^125182 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (125183-1) [2, 62591] := (Factorization.mul prime_2 (Factorization.mul prime_62591 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 62591 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 125183)^62591 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 125183)^2 ≠ 1
      reduce_mod_char; decide


theorem state_70 : Certified 445219 3113554 :=
  skip_cert (n := 445193) (x := 3113580) (t := 26) state_69 (by decide) (by decide) (Factorization.mul prime_199 (Factorization.mul prime_125183 Factorization.one)) (by decide)

theorem state_71 : Certified 445220 3113355 :=
  jump_cert (n := 445219) (x := 3113554) state_70 (by decide) (by decide) (by decide)

theorem prime_233 : Nat.Prime 233 := by norm_num

theorem prime_1069 : Nat.Prime 1069 := by norm_num

theorem prime_10691 : Nat.Prime 10691 := by
  apply lucas_primality 10691 (2 : ZMod 10691)
  · change (2 : ZMod 10691)^10690 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10691-1) [2, 5, 1069] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_1069 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 1069 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 10691)^5345 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 10691)^2138 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 10691)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_24910031 : Nat.Prime 24910031 := by
  apply lucas_primality 24910031 (11 : ZMod 24910031)
  · change (11 : ZMod 24910031)^24910030 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (24910031-1) [2, 5, 233, 10691] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_233 (Factorization.mul prime_10691 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 233 ∨ q = 10691 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 24910031)^12455015 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 24910031)^4982006 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 24910031)^106910 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 24910031)^2330 ≠ 1
      reduce_mod_char; decide


theorem state_72 : Certified 3558575 0 :=
  skip_cert (n := 445220) (x := 3113355) (t := 3113355) state_71 (by decide) (by decide) (Factorization.mul prime_24910031 Factorization.one) (by decide)

theorem state_73 : Certified 3558576 24910031 :=
  restart_cert (n := 3558575) state_72 (by decide) (fun _ => prime_24910031)

theorem prime_757 : Nat.Prime 757 := by norm_num

theorem prime_39856051 : Nat.Prime 39856051 := by
  apply lucas_primality 39856051 (7 : ZMod 39856051)
  · change (7 : ZMod 39856051)^39856050 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (39856051-1) [2, 3, 3, 3, 3, 5, 5, 13, 757] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_757 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 757 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 39856051)^19928025 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 39856051)^13285350 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 39856051)^7971210 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 39856051)^3065850 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 39856051)^52650 ≠ 1
      reduce_mod_char; decide


theorem state_74 : Certified 3558577 24910030 :=
  skip_cert (n := 3558576) (x := 24910031) (t := 1) state_73 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_39856051 Factorization.one)) (by decide)

theorem state_75 : Certified 3558578 24910025 :=
  jump_cert (n := 3558577) (x := 24910030) state_74 (by decide) (by decide) (by decide)

theorem prime_139 : Nat.Prime 139 := by norm_num

theorem prime_218509 : Nat.Prime 218509 := by
  apply lucas_primality 218509 (2 : ZMod 218509)
  · change (2 : ZMod 218509)^218508 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (218509-1) [2, 2, 3, 131, 139] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_131 (Factorization.mul prime_139 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 131 ∨ q = 139 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 218509)^109254 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 218509)^72836 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 218509)^1668 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 218509)^1572 ≠ 1
      reduce_mod_char; decide


theorem prime_10488433 : Nat.Prime 10488433 := by
  apply lucas_primality 10488433 (5 : ZMod 10488433)
  · change (5 : ZMod 10488433)^10488432 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10488433-1) [2, 2, 2, 2, 3, 218509] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_218509 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 218509 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 10488433)^5244216 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10488433)^3496144 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10488433)^48 ≠ 1
      reduce_mod_char; decide


theorem prime_19 : Nat.Prime 19 := by norm_num

theorem state_76 : Certified 3558596 24910007 :=
  skip_cert (n := 3558578) (x := 24910025) (t := 18) state_75 (by decide) (by decide) (Factorization.mul prime_19 (Factorization.mul prime_10488433 Factorization.one)) (by decide)

theorem state_77 : Certified 3558597 24909988 :=
  jump_cert (n := 3558596) (x := 24910007) state_76 (by decide) (by decide) (by decide)

theorem prime_157 : Nat.Prime 157 := by norm_num

theorem prime_4231 : Nat.Prime 4231 := by norm_num

theorem prime_199280101 : Nat.Prime 199280101 := by
  apply lucas_primality 199280101 (7 : ZMod 199280101)
  · change (7 : ZMod 199280101)^199280100 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (199280101-1) [2, 2, 3, 5, 5, 157, 4231] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_157 (Factorization.mul prime_4231 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 157 ∨ q = 4231 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 199280101)^99640050 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 199280101)^66426700 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 199280101)^39856020 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 199280101)^1269300 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 199280101)^47100 ≠ 1
      reduce_mod_char; decide


theorem state_78 : Certified 28468585 0 :=
  skip_cert (n := 3558597) (x := 24909988) (t := 24909988) state_77 (by decide) (by decide) (Factorization.mul prime_199280101 Factorization.one) (by decide)

theorem state_79 : Certified 28468586 199280101 :=
  restart_cert (n := 28468585) state_78 (by decide) (fun _ => prime_199280101)

theorem prime_617 : Nat.Prime 617 := by norm_num

theorem prime_138209 : Nat.Prime 138209 := by
  apply lucas_primality 138209 (3 : ZMod 138209)
  · change (3 : ZMod 138209)^138208 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (138209-1) [2, 2, 2, 2, 2, 7, 617] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_617 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 617 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 138209)^69104 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 138209)^19744 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 138209)^224 ≠ 1
      reduce_mod_char; decide


theorem prime_769 : Nat.Prime 769 := by norm_num

theorem state_80 : Certified 28468587 199280100 :=
  skip_cert (n := 28468586) (x := 199280101) (t := 1) state_79 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_769 (Factorization.mul prime_138209 Factorization.one)))) (by decide)

theorem state_81 : Certified 28468588 199280085 :=
  jump_cert (n := 28468587) (x := 199280100) state_80 (by decide) (by decide) (by decide)

theorem prime_12601 : Nat.Prime 12601 := by
  apply lucas_primality 12601 (11 : ZMod 12601)
  · change (11 : ZMod 12601)^12600 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12601-1) [2, 2, 2, 3, 3, 5, 5, 7] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_7 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 12601)^6300 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 12601)^4200 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 12601)^2520 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 12601)^1800 ≠ 1
      reduce_mod_char; decide


theorem prime_811 : Nat.Prime 811 := by norm_num

theorem prime_126517 : Nat.Prime 126517 := by
  apply lucas_primality 126517 (2 : ZMod 126517)
  · change (2 : ZMod 126517)^126516 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (126517-1) [2, 2, 3, 13, 811] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_811 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 811 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 126517)^63258 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 126517)^42172 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 126517)^9732 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 126517)^156 ≠ 1
      reduce_mod_char; decide


theorem state_82 : Certified 28476459 199272214 :=
  skip_cert (n := 28468588) (x := 199280085) (t := 7871) state_81 (by decide) (by decide) (Factorization.mul prime_12601 (Factorization.mul prime_126517 Factorization.one)) (by decide)

theorem state_83 : Certified 28476460 199259613 :=
  jump_cert (n := 28476459) (x := 199272214) state_82 (by decide) (by decide) (by decide)

theorem prime_31 : Nat.Prime 31 := by norm_num

theorem prime_9239 : Nat.Prime 9239 := by
  apply lucas_primality 9239 (19 : ZMod 9239)
  · change (19 : ZMod 9239)^9238 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9239-1) [2, 31, 149] := (Factorization.mul prime_2 (Factorization.mul prime_31 (Factorization.mul prime_149 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 31 ∨ q = 149 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (19 : ZMod 9239)^4619 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 9239)^298 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 9239)^62 ≠ 1
      reduce_mod_char; decide


theorem prime_69310979 : Nat.Prime 69310979 := by
  apply lucas_primality 69310979 (2 : ZMod 69310979)
  · change (2 : ZMod 69310979)^69310978 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (69310979-1) [2, 11, 11, 31, 9239] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_31 (Factorization.mul prime_9239 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 31 ∨ q = 9239 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 69310979)^34655489 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 69310979)^6300998 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 69310979)^2235838 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 69310979)^7502 ≠ 1
      reduce_mod_char; decide


theorem state_84 : Certified 28476470 199259603 :=
  skip_cert (n := 28476460) (x := 199259613) (t := 10) state_83 (by decide) (by decide) (Factorization.mul prime_23 (Factorization.mul prime_69310979 Factorization.one)) (by decide)

theorem state_85 : Certified 28476471 199259580 :=
  jump_cert (n := 28476470) (x := 199259603) state_84 (by decide) (by decide) (by decide)

theorem state_86 : Certified 28476472 199259577 :=
  jump_cert (n := 28476471) (x := 199259580) state_85 (by decide) (by decide) (by decide)

theorem prime_107 : Nat.Prime 107 := by norm_num

theorem prime_227 : Nat.Prime 227 := by norm_num

theorem prime_97157 : Nat.Prime 97157 := by
  apply lucas_primality 97157 (2 : ZMod 97157)
  · change (2 : ZMod 97157)^97156 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (97157-1) [2, 2, 107, 227] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_107 (Factorization.mul prime_227 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 107 ∨ q = 227 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 97157)^48578 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97157)^908 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97157)^428 ≠ 1
      reduce_mod_char; decide


theorem prime_5440793 : Nat.Prime 5440793 := by
  apply lucas_primality 5440793 (3 : ZMod 5440793)
  · change (3 : ZMod 5440793)^5440792 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5440793-1) [2, 2, 2, 7, 97157] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_97157 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 97157 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 5440793)^2720396 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5440793)^777256 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5440793)^56 ≠ 1
      reduce_mod_char; decide


theorem prime_293 : Nat.Prime 293 := by norm_num

theorem state_87 : Certified 28476711 199259338 :=
  skip_cert (n := 28476472) (x := 199259577) (t := 239) state_86 (by decide) (by decide) (Factorization.mul prime_293 (Factorization.mul prime_5440793 Factorization.one)) (by decide)

theorem state_88 : Certified 28476712 199259045 :=
  jump_cert (n := 28476711) (x := 199259338) state_87 (by decide) (by decide) (by decide)

theorem state_89 : Certified 28476713 199259040 :=
  jump_cert (n := 28476712) (x := 199259045) state_88 (by decide) (by decide) (by decide)

theorem prime_1987 : Nat.Prime 1987 := by norm_num

theorem prime_33918091 : Nat.Prime 33918091 := by
  apply lucas_primality 33918091 (7 : ZMod 33918091)
  · change (7 : ZMod 33918091)^33918090 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (33918091-1) [2, 3, 5, 569, 1987] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_569 (Factorization.mul prime_1987 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 569 ∨ q = 1987 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 33918091)^16959045 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 33918091)^11306030 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 33918091)^6783618 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 33918091)^59610 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 33918091)^17070 ≠ 1
      reduce_mod_char; decide


theorem state_90 : Certified 28476715 199259038 :=
  skip_cert (n := 28476713) (x := 199259040) (t := 2) state_89 (by decide) (by decide) (Factorization.mul prime_47 (Factorization.mul prime_33918091 Factorization.one)) (by decide)

theorem state_91 : Certified 28476716 199258991 :=
  jump_cert (n := 28476715) (x := 199259038) state_90 (by decide) (by decide) (by decide)

theorem prime_34841 : Nat.Prime 34841 := by
  apply lucas_primality 34841 (3 : ZMod 34841)
  · change (3 : ZMod 34841)^34840 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (34841-1) [2, 2, 2, 5, 13, 67] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_67 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 13 ∨ q = 67 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 34841)^17420 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 34841)^6968 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 34841)^2680 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 34841)^520 ≠ 1
      reduce_mod_char; decide


theorem prime_9151 : Nat.Prime 9151 := by
  apply lucas_primality 9151 (3 : ZMod 9151)
  · change (3 : ZMod 9151)^9150 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9151-1) [2, 3, 5, 5, 61] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_61 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 61 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 9151)^4575 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9151)^3050 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9151)^1830 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9151)^150 ≠ 1
      reduce_mod_char; decide


theorem state_92 : Certified 28476717 199258990 :=
  skip_cert (n := 28476716) (x := 199258991) (t := 1) state_91 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_9151 (Factorization.mul prime_34841 Factorization.one))) (by decide)

theorem state_93 : Certified 28476718 199258985 :=
  jump_cert (n := 28476717) (x := 199258990) state_92 (by decide) (by decide) (by decide)

theorem prime_16943 : Nat.Prime 16943 := by
  apply lucas_primality 16943 (5 : ZMod 16943)
  · change (5 : ZMod 16943)^16942 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16943-1) [2, 43, 197] := (Factorization.mul prime_2 (Factorization.mul prime_43 (Factorization.mul prime_197 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 43 ∨ q = 197 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 16943)^8471 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 16943)^394 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 16943)^86 ≠ 1
      reduce_mod_char; decide


theorem state_94 : Certified 28476720 199258983 :=
  skip_cert (n := 28476718) (x := 199258985) (t := 2) state_93 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_79 (Factorization.mul prime_397 (Factorization.mul prime_16943 Factorization.one)))) (by decide)

theorem state_95 : Certified 28476721 199258980 :=
  jump_cert (n := 28476720) (x := 199258983) state_94 (by decide) (by decide) (by decide)

theorem prime_311 : Nat.Prime 311 := by norm_num

theorem prime_6221 : Nat.Prime 6221 := by
  apply lucas_primality 6221 (3 : ZMod 6221)
  · change (3 : ZMod 6221)^6220 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6221-1) [2, 2, 5, 311] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_311 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 311 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 6221)^3110 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6221)^1244 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6221)^20 ≠ 1
      reduce_mod_char; decide


theorem prime_613 : Nat.Prime 613 := by norm_num

theorem prime_13487 : Nat.Prime 13487 := by
  apply lucas_primality 13487 (5 : ZMod 13487)
  · change (5 : ZMod 13487)^13486 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13487-1) [2, 11, 613] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_613 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 613 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 13487)^6743 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13487)^1226 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13487)^22 ≠ 1
      reduce_mod_char; decide


theorem state_96 : Certified 28476735 199258966 :=
  skip_cert (n := 28476721) (x := 199258980) (t := 14) state_95 (by decide) (by decide) (Factorization.mul prime_19 (Factorization.mul prime_6221 (Factorization.mul prime_13487 Factorization.one))) (by decide)

theorem state_97 : Certified 28476736 199258947 :=
  jump_cert (n := 28476735) (x := 199258966) state_96 (by decide) (by decide) (by decide)

theorem prime_7121 : Nat.Prime 7121 := by
  apply lucas_primality 7121 (3 : ZMod 7121)
  · change (3 : ZMod 7121)^7120 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7121-1) [2, 2, 2, 2, 5, 89] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_89 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 89 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 7121)^3560 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7121)^1424 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7121)^80 ≠ 1
      reduce_mod_char; decide


theorem prime_3109 : Nat.Prime 3109 := by norm_num

theorem prime_12437 : Nat.Prime 12437 := by
  apply lucas_primality 12437 (2 : ZMod 12437)
  · change (2 : ZMod 12437)^12436 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12437-1) [2, 2, 3109] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3109 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 12437)^6218 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12437)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_1594149787 : Nat.Prime 1594149787 := by
  apply lucas_primality 1594149787 (5 : ZMod 1594149787)
  · change (5 : ZMod 1594149787)^1594149786 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1594149787-1) [2, 3, 3, 7121, 12437] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7121 (Factorization.mul prime_12437 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7121 ∨ q = 12437 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 1594149787)^797074893 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1594149787)^531383262 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1594149787)^223866 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1594149787)^128178 ≠ 1
      reduce_mod_char; decide


theorem state_98 : Certified 227735683 0 :=
  skip_cert (n := 28476736) (x := 199258947) (t := 199258947) state_97 (by decide) (by decide) (Factorization.mul prime_1594149787 Factorization.one) (by decide)

theorem state_99 : Certified 227735684 1594149787 :=
  restart_cert (n := 227735683) state_98 (by decide) (fun _ => prime_1594149787)

theorem prime_11953 : Nat.Prime 11953 := by
  apply lucas_primality 11953 (5 : ZMod 11953)
  · change (5 : ZMod 11953)^11952 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11953-1) [2, 2, 2, 2, 3, 3, 83] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_83 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 83 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 11953)^5976 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11953)^3984 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11953)^144 ≠ 1
      reduce_mod_char; decide


theorem prime_764993 : Nat.Prime 764993 := by
  apply lucas_primality 764993 (3 : ZMod 764993)
  · change (3 : ZMod 764993)^764992 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (764993-1) [2, 2, 2, 2, 2, 2, 11953] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11953 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11953 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 764993)^382496 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 764993)^64 ≠ 1
      reduce_mod_char; decide


theorem prime_463 : Nat.Prime 463 := by norm_num

theorem prime_5557 : Nat.Prime 5557 := by
  apply lucas_primality 5557 (2 : ZMod 5557)
  · change (2 : ZMod 5557)^5556 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5557-1) [2, 2, 3, 463] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_463 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 463 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 5557)^2778 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5557)^1852 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5557)^12 ≠ 1
      reduce_mod_char; decide


theorem state_100 : Certified 227735685 1594149786 :=
  skip_cert (n := 227735684) (x := 1594149787) (t := 1) state_99 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_5557 (Factorization.mul prime_764993 Factorization.one))) (by decide)

theorem state_101 : Certified 227735686 1594149783 :=
  jump_cert (n := 227735685) (x := 1594149786) state_100 (by decide) (by decide) (by decide)

theorem prime_2281 : Nat.Prime 2281 := by norm_num

theorem prime_364961 : Nat.Prime 364961 := by
  apply lucas_primality 364961 (3 : ZMod 364961)
  · change (3 : ZMod 364961)^364960 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (364961-1) [2, 2, 2, 2, 2, 5, 2281] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_2281 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 2281 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 364961)^182480 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 364961)^72992 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 364961)^160 ≠ 1
      reduce_mod_char; decide


theorem prime_11678753 : Nat.Prime 11678753 := by
  apply lucas_primality 11678753 (3 : ZMod 11678753)
  · change (3 : ZMod 11678753)^11678752 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11678753-1) [2, 2, 2, 2, 2, 364961] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_364961 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 364961 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 11678753)^5839376 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11678753)^32 ≠ 1
      reduce_mod_char; decide


theorem prime_981015253 : Nat.Prime 981015253 := by
  apply lucas_primality 981015253 (5 : ZMod 981015253)
  · change (5 : ZMod 981015253)^981015252 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (981015253-1) [2, 2, 3, 7, 11678753] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_11678753 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11678753 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 981015253)^490507626 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 981015253)^327005084 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 981015253)^140145036 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 981015253)^84 ≠ 1
      reduce_mod_char; decide


theorem state_102 : Certified 227735691 1594149778 :=
  skip_cert (n := 227735686) (x := 1594149783) (t := 5) state_101 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_981015253 Factorization.one)) (by decide)

theorem state_103 : Certified 227735692 1594149765 :=
  jump_cert (n := 227735691) (x := 1594149778) state_102 (by decide) (by decide) (by decide)

theorem state_104 : Certified 227735693 1594149760 :=
  jump_cert (n := 227735692) (x := 1594149765) state_103 (by decide) (by decide) (by decide)

theorem prime_71 : Nat.Prime 71 := by norm_num

theorem prime_17467 : Nat.Prime 17467 := by
  apply lucas_primality 17467 (3 : ZMod 17467)
  · change (3 : ZMod 17467)^17466 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (17467-1) [2, 3, 41, 71] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_41 (Factorization.mul prime_71 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 41 ∨ q = 71 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 17467)^8733 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 17467)^5822 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 17467)^426 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 17467)^246 ≠ 1
      reduce_mod_char; decide


theorem prime_1223 : Nat.Prime 1223 := by norm_num

theorem state_105 : Certified 227735694 1594149759 :=
  skip_cert (n := 227735693) (x := 1594149760) (t := 1) state_104 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_199 (Factorization.mul prime_1223 (Factorization.mul prime_17467 Factorization.one)))) (by decide)

theorem state_106 : Certified 227735695 1594149756 :=
  jump_cert (n := 227735694) (x := 1594149759) state_105 (by decide) (by decide) (by decide)

theorem prime_1999 : Nat.Prime 1999 := by norm_num

theorem prime_47977 : Nat.Prime 47977 := by
  apply lucas_primality 47977 (7 : ZMod 47977)
  · change (7 : ZMod 47977)^47976 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (47977-1) [2, 2, 2, 3, 1999] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1999 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1999 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 47977)^23988 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 47977)^15992 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 47977)^24 ≠ 1
      reduce_mod_char; decide


theorem prime_6329 : Nat.Prime 6329 := by
  apply lucas_primality 6329 (3 : ZMod 6329)
  · change (3 : ZMod 6329)^6328 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6329-1) [2, 2, 2, 7, 113] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_113 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 113 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 6329)^3164 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6329)^904 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6329)^56 ≠ 1
      reduce_mod_char; decide


theorem prime_265819 : Nat.Prime 265819 := by
  apply lucas_primality 265819 (2 : ZMod 265819)
  · change (2 : ZMod 265819)^265818 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (265819-1) [2, 3, 7, 6329] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_6329 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 6329 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 265819)^132909 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 265819)^88606 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 265819)^37974 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 265819)^42 ≠ 1
      reduce_mod_char; decide


theorem state_107 : Certified 227753672 1594131779 :=
  skip_cert (n := 227735695) (x := 1594149756) (t := 17977) state_106 (by decide) (by decide) (Factorization.mul prime_47977 (Factorization.mul prime_265819 Factorization.one)) (by decide)

theorem state_108 : Certified 227753673 1594083802 :=
  jump_cert (n := 227753672) (x := 1594131779) state_107 (by decide) (by decide) (by decide)

theorem prime_1637501 : Nat.Prime 1637501 := by
  apply lucas_primality 1637501 (2 : ZMod 1637501)
  · change (2 : ZMod 1637501)^1637500 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1637501-1) [2, 2, 5, 5, 5, 5, 5, 131] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_131 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 131 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 1637501)^818750 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1637501)^327500 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1637501)^12500 ≠ 1
      reduce_mod_char; decide


theorem prime_3275003 : Nat.Prime 3275003 := by
  apply lucas_primality 3275003 (2 : ZMod 3275003)
  · change (2 : ZMod 3275003)^3275002 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3275003-1) [2, 1637501] := (Factorization.mul prime_2 (Factorization.mul prime_1637501 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1637501 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 3275003)^1637501 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3275003)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_19650019 : Nat.Prime 19650019 := by
  apply lucas_primality 19650019 (2 : ZMod 19650019)
  · change (2 : ZMod 19650019)^19650018 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19650019-1) [2, 3, 3275003] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3275003 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 3275003 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 19650019)^9825009 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19650019)^6550006 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19650019)^6 ≠ 1
      reduce_mod_char; decide


theorem state_109 : Certified 227753676 1594083799 :=
  skip_cert (n := 227753673) (x := 1594083802) (t := 3) state_108 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_59 (Factorization.mul prime_19650019 Factorization.one))) (by decide)

theorem state_110 : Certified 227753677 1594083788 :=
  jump_cert (n := 227753676) (x := 1594083799) state_109 (by decide) (by decide) (by decide)

theorem prime_1229 : Nat.Prime 1229 := by norm_num

theorem prime_46703 : Nat.Prime 46703 := by
  apply lucas_primality 46703 (5 : ZMod 46703)
  · change (5 : ZMod 46703)^46702 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (46703-1) [2, 19, 1229] := (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_1229 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 1229 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 46703)^23351 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 46703)^2458 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 46703)^38 ≠ 1
      reduce_mod_char; decide


theorem prime_93407 : Nat.Prime 93407 := by
  apply lucas_primality 93407 (5 : ZMod 93407)
  · change (5 : ZMod 93407)^93406 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (93407-1) [2, 46703] := (Factorization.mul prime_2 (Factorization.mul prime_46703 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 46703 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 93407)^46703 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 93407)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_2802211 : Nat.Prime 2802211 := by
  apply lucas_primality 2802211 (2 : ZMod 2802211)
  · change (2 : ZMod 2802211)^2802210 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2802211-1) [2, 3, 5, 93407] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_93407 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 93407 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 2802211)^1401105 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2802211)^934070 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2802211)^560442 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2802211)^30 ≠ 1
      reduce_mod_char; decide


theorem state_111 : Certified 227753679 1594083786 :=
  skip_cert (n := 227753677) (x := 1594083788) (t := 2) state_110 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_37 (Factorization.mul prime_41 (Factorization.mul prime_2802211 Factorization.one)))) (by decide)

theorem state_112 : Certified 227753680 1594083783 :=
  jump_cert (n := 227753679) (x := 1594083786) state_111 (by decide) (by decide) (by decide)

theorem prime_21433 : Nat.Prime 21433 := by
  apply lucas_primality 21433 (5 : ZMod 21433)
  · change (5 : ZMod 21433)^21432 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21433-1) [2, 2, 2, 3, 19, 47] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_47 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 47 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 21433)^10716 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21433)^7144 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21433)^1128 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21433)^456 ≠ 1
      reduce_mod_char; decide


theorem prime_342929 : Nat.Prime 342929 := by
  apply lucas_primality 342929 (3 : ZMod 342929)
  · change (3 : ZMod 342929)^342928 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (342929-1) [2, 2, 2, 2, 21433] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_21433 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 21433 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 342929)^171464 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 342929)^16 ≠ 1
      reduce_mod_char; decide


theorem prime_685859 : Nat.Prime 685859 := by
  apply lucas_primality 685859 (2 : ZMod 685859)
  · change (2 : ZMod 685859)^685858 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (685859-1) [2, 342929] := (Factorization.mul prime_2 (Factorization.mul prime_342929 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 342929 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 685859)^342929 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 685859)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_12752862247 : Nat.Prime 12752862247 := by
  apply lucas_primality 12752862247 (3 : ZMod 12752862247)
  · change (3 : ZMod 12752862247)^12752862246 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12752862247-1) [2, 3, 3, 1033, 685859] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_1033 (Factorization.mul prime_685859 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1033 ∨ q = 685859 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 12752862247)^6376431123 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12752862247)^4250954082 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12752862247)^12345462 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12752862247)^18594 ≠ 1
      reduce_mod_char; decide


theorem state_113 : Certified 1821837463 0 :=
  skip_cert (n := 227753680) (x := 1594083783) (t := 1594083783) state_112 (by decide) (by decide) (Factorization.mul prime_12752862247 Factorization.one) (by decide)

theorem state_114 : Certified 1821837464 12752862247 :=
  restart_cert (n := 1821837463) state_113 (by decide) (fun _ => prime_12752862247)

theorem prime_929 : Nat.Prime 929 := by norm_num

theorem prime_307 : Nat.Prime 307 := by norm_num

theorem prime_14737 : Nat.Prime 14737 := by
  apply lucas_primality 14737 (10 : ZMod 14737)
  · change (10 : ZMod 14737)^14736 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14737-1) [2, 2, 2, 2, 3, 307] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_307 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 307 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (10 : ZMod 14737)^7368 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 14737)^4912 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 14737)^48 ≠ 1
      reduce_mod_char; decide


theorem prime_36606709 : Nat.Prime 36606709 := by
  apply lucas_primality 36606709 (6 : ZMod 36606709)
  · change (6 : ZMod 36606709)^36606708 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (36606709-1) [2, 2, 3, 3, 3, 23, 14737] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_14737 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 14737 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 36606709)^18303354 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 36606709)^12202236 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 36606709)^1591596 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 36606709)^2484 ≠ 1
      reduce_mod_char; decide


theorem state_115 : Certified 1821837465 12752862246 :=
  skip_cert (n := 1821837464) (x := 12752862247) (t := 1) state_114 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_929 (Factorization.mul prime_36606709 Factorization.one))) (by decide)

theorem state_116 : Certified 1821837466 12752862243 :=
  jump_cert (n := 1821837465) (x := 12752862246) state_115 (by decide) (by decide) (by decide)

theorem prime_3733 : Nat.Prime 3733 := by norm_num

theorem prime_3881 : Nat.Prime 3881 := by norm_num

theorem prime_202828823 : Nat.Prime 202828823 := by
  apply lucas_primality 202828823 (5 : ZMod 202828823)
  · change (5 : ZMod 202828823)^202828822 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (202828823-1) [2, 7, 3733, 3881] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_3733 (Factorization.mul prime_3881 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 3733 ∨ q = 3881 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 202828823)^101414411 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 202828823)^28975546 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 202828823)^54334 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 202828823)^52262 ≠ 1
      reduce_mod_char; decide


theorem prime_503 : Nat.Prime 503 := by norm_num

theorem state_117 : Certified 1821837903 12752861806 :=
  skip_cert (n := 1821837466) (x := 12752862243) (t := 437) state_116 (by decide) (by decide) (Factorization.mul prime_503 (Factorization.mul prime_202828823 Factorization.one)) (by decide)

theorem state_118 : Certified 1821837904 12752861303 :=
  jump_cert (n := 1821837903) (x := 12752861806) state_117 (by decide) (by decide) (by decide)

theorem prime_887 : Nat.Prime 887 := by norm_num

theorem prime_665251 : Nat.Prime 665251 := by
  apply lucas_primality 665251 (3 : ZMod 665251)
  · change (3 : ZMod 665251)^665250 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (665251-1) [2, 3, 5, 5, 5, 887] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_887 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 887 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 665251)^332625 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 665251)^221750 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 665251)^133050 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 665251)^750 ≠ 1
      reduce_mod_char; decide


theorem prime_94465643 : Nat.Prime 94465643 := by
  apply lucas_primality 94465643 (2 : ZMod 94465643)
  · change (2 : ZMod 94465643)^94465642 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (94465643-1) [2, 71, 665251] := (Factorization.mul prime_2 (Factorization.mul prime_71 (Factorization.mul prime_665251 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 71 ∨ q = 665251 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 94465643)^47232821 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 94465643)^1330502 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 94465643)^142 ≠ 1
      reduce_mod_char; decide


theorem prime_6801526297 : Nat.Prime 6801526297 := by
  apply lucas_primality 6801526297 (10 : ZMod 6801526297)
  · change (10 : ZMod 6801526297)^6801526296 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6801526297-1) [2, 2, 2, 3, 3, 94465643] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_94465643 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 94465643 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (10 : ZMod 6801526297)^3400763148 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 6801526297)^2267175432 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 6801526297)^72 ≠ 1
      reduce_mod_char; decide


theorem state_119 : Certified 1821837906 12752861301 :=
  skip_cert (n := 1821837904) (x := 12752861303) (t := 2) state_118 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_6801526297 Factorization.one))) (by decide)

theorem state_120 : Certified 1821837907 12752861298 :=
  jump_cert (n := 1821837906) (x := 12752861301) state_119 (by decide) (by decide) (by decide)

theorem prime_181 : Nat.Prime 181 := by norm_num

theorem prime_3067 : Nat.Prime 3067 := by norm_num

theorem prime_12269 : Nat.Prime 12269 := by
  apply lucas_primality 12269 (2 : ZMod 12269)
  · change (2 : ZMod 12269)^12268 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12269-1) [2, 2, 3067] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3067 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3067 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 12269)^6134 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12269)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_253158547 : Nat.Prime 253158547 := by
  apply lucas_primality 253158547 (2 : ZMod 253158547)
  · change (2 : ZMod 253158547)^253158546 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (253158547-1) [2, 3, 19, 181, 12269] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_181 (Factorization.mul prime_12269 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 181 ∨ q = 12269 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 253158547)^126579273 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 253158547)^84386182 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 253158547)^13324134 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 253158547)^1398666 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 253158547)^20634 ≠ 1
      reduce_mod_char; decide


theorem state_121 : Certified 1821837915 12752861290 :=
  skip_cert (n := 1821837907) (x := 12752861298) (t := 8) state_120 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_31 (Factorization.mul prime_253158547 Factorization.one))) (by decide)

theorem state_122 : Certified 1821837916 12752861277 :=
  jump_cert (n := 1821837915) (x := 12752861290) state_121 (by decide) (by decide) (by decide)

theorem state_123 : Certified 1821837917 12752861236 :=
  jump_cert (n := 1821837916) (x := 12752861277) state_122 (by decide) (by decide) (by decide)

theorem prime_2615971643 : Nat.Prime 2615971643 := by
  apply lucas_primality 2615971643 (2 : ZMod 2615971643)
  · change (2 : ZMod 2615971643)^2615971642 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2615971643-1) [2, 19, 31, 181, 12269] := (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_31 (Factorization.mul prime_181 (Factorization.mul prime_12269 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 31 ∨ q = 181 ∨ q = 12269 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 2615971643)^1307985821 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2615971643)^137682718 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2615971643)^84386182 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2615971643)^14452882 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2615971643)^213218 ≠ 1
      reduce_mod_char; decide


theorem state_124 : Certified 1821837918 12752861235 :=
  skip_cert (n := 1821837917) (x := 12752861236) (t := 1) state_123 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_2615971643 Factorization.one))) (by decide)

theorem state_125 : Certified 1821837919 12752861232 :=
  jump_cert (n := 1821837918) (x := 12752861235) state_124 (by decide) (by decide) (by decide)

theorem prime_1049 : Nat.Prime 1049 := by norm_num

theorem prime_719 : Nat.Prime 719 := by norm_num

theorem prime_10067 : Nat.Prime 10067 := by
  apply lucas_primality 10067 (2 : ZMod 10067)
  · change (2 : ZMod 10067)^10066 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10067-1) [2, 7, 719] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_719 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 719 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 10067)^5033 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 10067)^1438 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 10067)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_9661 : Nat.Prime 9661 := by
  apply lucas_primality 9661 (2 : ZMod 9661)
  · change (2 : ZMod 9661)^9660 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9661-1) [2, 2, 3, 5, 7, 23] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_23 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 23 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 9661)^4830 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9661)^3220 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9661)^1932 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9661)^1380 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9661)^420 ≠ 1
      reduce_mod_char; decide


theorem state_126 : Certified 1821838311 12752860840 :=
  skip_cert (n := 1821837919) (x := 12752861232) (t := 392) state_125 (by decide) (by decide) (Factorization.mul prime_1049 (Factorization.mul prime_9661 (Factorization.mul prime_10067 Factorization.one))) (by decide)

theorem state_127 : Certified 1821838312 12752859791 :=
  jump_cert (n := 1821838311) (x := 12752860840) state_126 (by decide) (by decide) (by decide)

theorem prime_883 : Nat.Prime 883 := by norm_num

theorem prime_534913 : Nat.Prime 534913 := by
  apply lucas_primality 534913 (5 : ZMod 534913)
  · change (5 : ZMod 534913)^534912 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (534913-1) [2, 2, 2, 2, 2, 2, 2, 3, 7, 199] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_199 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 199 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 534913)^267456 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 534913)^178304 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 534913)^76416 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 534913)^2688 ≠ 1
      reduce_mod_char; decide


theorem prime_1889312717 : Nat.Prime 1889312717 := by
  apply lucas_primality 1889312717 (2 : ZMod 1889312717)
  · change (2 : ZMod 1889312717)^1889312716 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1889312717-1) [2, 2, 883, 534913] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_883 (Factorization.mul prime_534913 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 883 ∨ q = 534913 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 1889312717)^944656358 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1889312717)^2139652 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1889312717)^3532 ≠ 1
      reduce_mod_char; decide


theorem prime_11335876303 : Nat.Prime 11335876303 := by
  apply lucas_primality 11335876303 (3 : ZMod 11335876303)
  · change (3 : ZMod 11335876303)^11335876302 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11335876303-1) [2, 3, 1889312717] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1889312717 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1889312717 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 11335876303)^5667938151 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11335876303)^3778625434 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11335876303)^6 ≠ 1
      reduce_mod_char; decide


theorem state_128 : Certified 1821838314 12752859789 :=
  skip_cert (n := 1821838312) (x := 12752859791) (t := 2) state_127 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_11335876303 Factorization.one))) (by decide)

theorem state_129 : Certified 1821838315 12752859780 :=
  jump_cert (n := 1821838314) (x := 12752859789) state_128 (by decide) (by decide) (by decide)

theorem prime_19961 : Nat.Prime 19961 := by
  apply lucas_primality 19961 (6 : ZMod 19961)
  · change (6 : ZMod 19961)^19960 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19961-1) [2, 2, 2, 5, 499] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_499 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 499 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 19961)^9980 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 19961)^3992 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 19961)^40 ≠ 1
      reduce_mod_char; decide


theorem prime_401 : Nat.Prime 401 := by norm_num

theorem prime_7219 : Nat.Prime 7219 := by
  apply lucas_primality 7219 (2 : ZMod 7219)
  · change (2 : ZMod 7219)^7218 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7219-1) [2, 3, 3, 401] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_401 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 401 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 7219)^3609 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7219)^2406 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7219)^18 ≠ 1
      reduce_mod_char; decide


theorem prime_86629 : Nat.Prime 86629 := by
  apply lucas_primality 86629 (2 : ZMod 86629)
  · change (2 : ZMod 86629)^86628 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (86629-1) [2, 2, 3, 7219] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7219 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7219 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 86629)^43314 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 86629)^28876 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 86629)^12 ≠ 1
      reduce_mod_char; decide


theorem state_130 : Certified 1821838360 12752859735 :=
  skip_cert (n := 1821838315) (x := 12752859780) (t := 45) state_129 (by decide) (by decide) (Factorization.mul prime_59 (Factorization.mul prime_19961 (Factorization.mul prime_86629 Factorization.one))) (by decide)

theorem state_131 : Certified 1821838361 12752859676 :=
  jump_cert (n := 1821838360) (x := 12752859735) state_130 (by decide) (by decide) (by decide)

theorem prime_14029 : Nat.Prime 14029 := by
  apply lucas_primality 14029 (6 : ZMod 14029)
  · change (6 : ZMod 14029)^14028 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14029-1) [2, 2, 3, 7, 167] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_167 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 167 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 14029)^7014 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 14029)^4676 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 14029)^2004 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 14029)^84 ≠ 1
      reduce_mod_char; decide


theorem prime_271 : Nat.Prime 271 := by norm_num

theorem prime_1789 : Nat.Prime 1789 := by norm_num

theorem state_132 : Certified 1821838362 12752859675 :=
  skip_cert (n := 1821838361) (x := 12752859676) (t := 1) state_131 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_271 (Factorization.mul prime_1789 (Factorization.mul prime_14029 Factorization.one))))) (by decide)

theorem state_133 : Certified 1821838363 12752859660 :=
  jump_cert (n := 1821838362) (x := 12752859675) state_132 (by decide) (by decide) (by decide)

theorem prime_5741 : Nat.Prime 5741 := by
  apply lucas_primality 5741 (2 : ZMod 5741)
  · change (2 : ZMod 5741)^5740 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5741-1) [2, 2, 5, 7, 41] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_41 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 41 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 5741)^2870 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5741)^1148 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5741)^820 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5741)^140 ≠ 1
      reduce_mod_char; decide


theorem prime_148091 : Nat.Prime 148091 := by
  apply lucas_primality 148091 (2 : ZMod 148091)
  · change (2 : ZMod 148091)^148090 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (148091-1) [2, 5, 59, 251] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_59 (Factorization.mul prime_251 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 59 ∨ q = 251 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 148091)^74045 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 148091)^29618 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 148091)^2510 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 148091)^590 ≠ 1
      reduce_mod_char; decide


theorem prime_2961821 : Nat.Prime 2961821 := by
  apply lucas_primality 2961821 (3 : ZMod 2961821)
  · change (3 : ZMod 2961821)^2961820 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2961821-1) [2, 2, 5, 148091] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_148091 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 148091 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 2961821)^1480910 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2961821)^592364 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2961821)^20 ≠ 1
      reduce_mod_char; decide


theorem prime_102022886167 : Nat.Prime 102022886167 := by
  apply lucas_primality 102022886167 (3 : ZMod 102022886167)
  · change (3 : ZMod 102022886167)^102022886166 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (102022886167-1) [2, 3, 5741, 2961821] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5741 (Factorization.mul prime_2961821 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5741 ∨ q = 2961821 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 102022886167)^51011443083 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 102022886167)^34007628722 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 102022886167)^17770926 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 102022886167)^34446 ≠ 1
      reduce_mod_char; decide


theorem state_134 : Certified 14574698023 0 :=
  skip_cert (n := 1821838363) (x := 12752859660) (t := 12752859660) state_133 (by decide) (by decide) (Factorization.mul prime_102022886167 Factorization.one) (by decide)

theorem state_135 : Certified 14574698024 102022886167 :=
  restart_cert (n := 14574698023) state_134 (by decide) (fun _ => prime_102022886167)

theorem prime_241 : Nat.Prime 241 := by norm_num

theorem prime_76343 : Nat.Prime 76343 := by
  apply lucas_primality 76343 (5 : ZMod 76343)
  · change (5 : ZMod 76343)^76342 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (76343-1) [2, 7, 7, 19, 41] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_19 (Factorization.mul prime_41 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 19 ∨ q = 41 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 76343)^38171 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 76343)^10906 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 76343)^4018 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 76343)^1862 ≠ 1
      reduce_mod_char; decide


theorem state_136 : Certified 14574698025 102022886166 :=
  skip_cert (n := 14574698024) (x := 102022886167) (t := 1) state_135 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_53 (Factorization.mul prime_241 (Factorization.mul prime_76343 Factorization.one))))))) (by decide)

theorem state_137 : Certified 14574698026 102022886163 :=
  jump_cert (n := 14574698025) (x := 102022886166) state_136 (by decide) (by decide) (by decide)

theorem prime_1973 : Nat.Prime 1973 := by norm_num

theorem prime_87421 : Nat.Prime 87421 := by
  apply lucas_primality 87421 (6 : ZMod 87421)
  · change (6 : ZMod 87421)^87420 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (87421-1) [2, 2, 3, 5, 31, 47] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_31 (Factorization.mul prime_47 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 31 ∨ q = 47 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 87421)^43710 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 87421)^29140 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 87421)^17484 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 87421)^2820 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 87421)^1860 ≠ 1
      reduce_mod_char; decide


theorem prime_413676173 : Nat.Prime 413676173 := by
  apply lucas_primality 413676173 (3 : ZMod 413676173)
  · change (3 : ZMod 413676173)^413676172 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (413676173-1) [2, 2, 7, 13, 13, 87421] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_13 (Factorization.mul prime_87421 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 13 ∨ q = 87421 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 413676173)^206838086 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 413676173)^59096596 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 413676173)^31821244 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 413676173)^4732 ≠ 1
      reduce_mod_char; decide


theorem state_138 : Certified 14574699256 102022884933 :=
  skip_cert (n := 14574698026) (x := 102022886163) (t := 1230) state_137 (by decide) (by decide) (Factorization.mul prime_1973 (Factorization.mul prime_413676173 Factorization.one)) (by decide)

theorem state_139 : Certified 14574699257 102022882960 :=
  jump_cert (n := 14574699256) (x := 102022884933) state_138 (by decide) (by decide) (by decide)

theorem state_140 : Certified 14574699258 102022882845 :=
  jump_cert (n := 14574699257) (x := 102022882960) state_139 (by decide) (by decide) (by decide)

theorem state_141 : Certified 14574699259 102022882842 :=
  jump_cert (n := 14574699258) (x := 102022882845) state_140 (by decide) (by decide) (by decide)

theorem prime_1394441 : Nat.Prime 1394441 := by
  apply lucas_primality 1394441 (3 : ZMod 1394441)
  · change (3 : ZMod 1394441)^1394440 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1394441-1) [2, 2, 2, 5, 71, 491] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_71 (Factorization.mul prime_491 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 71 ∨ q = 491 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 1394441)^697220 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1394441)^278888 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1394441)^19640 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1394441)^2840 ≠ 1
      reduce_mod_char; decide


theorem prime_36255467 : Nat.Prime 36255467 := by
  apply lucas_primality 36255467 (2 : ZMod 36255467)
  · change (2 : ZMod 36255467)^36255466 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (36255467-1) [2, 13, 1394441] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_1394441 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 1394441 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 36255467)^18127733 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36255467)^2788882 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36255467)^26 ≠ 1
      reduce_mod_char; decide


theorem prime_507576539 : Nat.Prime 507576539 := by
  apply lucas_primality 507576539 (6 : ZMod 507576539)
  · change (6 : ZMod 507576539)^507576538 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (507576539-1) [2, 7, 36255467] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_36255467 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 36255467 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 507576539)^253788269 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 507576539)^72510934 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 507576539)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_816183074713 : Nat.Prime 816183074713 := by
  apply lucas_primality 816183074713 (5 : ZMod 816183074713)
  · change (5 : ZMod 816183074713)^816183074712 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (816183074713-1) [2, 2, 2, 3, 67, 507576539] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_67 (Factorization.mul prime_507576539 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 67 ∨ q = 507576539 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 816183074713)^408091537356 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 816183074713)^272061024904 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 816183074713)^12181836936 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 816183074713)^1608 ≠ 1
      reduce_mod_char; decide


theorem state_142 : Certified 116597582101 0 :=
  skip_cert (n := 14574699259) (x := 102022882842) (t := 102022882842) state_141 (by decide) (by decide) (Factorization.mul prime_816183074713 Factorization.one) (by decide)

theorem state_143 : Certified 116597582102 816183074713 :=
  restart_cert (n := 116597582101) state_142 (by decide) (fun _ => prime_816183074713)

theorem prime_283 : Nat.Prime 283 := by norm_num

theorem prime_29633 : Nat.Prime 29633 := by
  apply lucas_primality 29633 (3 : ZMod 29633)
  · change (3 : ZMod 29633)^29632 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (29633-1) [2, 2, 2, 2, 2, 2, 463] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_463 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 463 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 29633)^14816 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 29633)^64 ≠ 1
      reduce_mod_char; decide


theorem prime_197862563567 : Nat.Prime 197862563567 := by
  apply lucas_primality 197862563567 (5 : ZMod 197862563567)
  · change (5 : ZMod 197862563567)^197862563566 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (197862563567-1) [2, 47, 251, 283, 29633] := (Factorization.mul prime_2 (Factorization.mul prime_47 (Factorization.mul prime_251 (Factorization.mul prime_283 (Factorization.mul prime_29633 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 47 ∨ q = 251 ∨ q = 283 ∨ q = 29633 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 197862563567)^98931281783 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 197862563567)^4209841778 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 197862563567)^788297066 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 197862563567)^699161002 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 197862563567)^6677102 ≠ 1
      reduce_mod_char; decide


theorem state_144 : Certified 116597582103 816183074712 :=
  skip_cert (n := 116597582102) (x := 816183074713) (t := 1) state_143 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_197862563567 Factorization.one))) (by decide)

theorem state_145 : Certified 116597582104 816183074709 :=
  jump_cert (n := 116597582103) (x := 816183074712) state_144 (by decide) (by decide) (by decide)

theorem prime_20231 : Nat.Prime 20231 := by
  apply lucas_primality 20231 (29 : ZMod 20231)
  · change (29 : ZMod 20231)^20230 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20231-1) [2, 5, 7, 17, 17] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_17 (Factorization.mul prime_17 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 17 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (29 : ZMod 20231)^10115 ≠ 1
      reduce_mod_char; decide
    · change (29 : ZMod 20231)^4046 ≠ 1
      reduce_mod_char; decide
    · change (29 : ZMod 20231)^2890 ≠ 1
      reduce_mod_char; decide
    · change (29 : ZMod 20231)^1190 ≠ 1
      reduce_mod_char; decide


theorem prime_728317 : Nat.Prime 728317 := by
  apply lucas_primality 728317 (5 : ZMod 728317)
  · change (5 : ZMod 728317)^728316 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (728317-1) [2, 2, 3, 3, 20231] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_20231 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 20231 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 728317)^364158 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 728317)^242772 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 728317)^36 ≠ 1
      reduce_mod_char; decide


theorem prime_353 : Nat.Prime 353 := by norm_num

theorem state_146 : Certified 116597582130 816183074683 :=
  skip_cert (n := 116597582104) (x := 816183074709) (t := 26) state_145 (by decide) (by decide) (Factorization.mul prime_109 (Factorization.mul prime_233 (Factorization.mul prime_353 (Factorization.mul prime_728317 Factorization.one)))) (by decide)

theorem state_147 : Certified 116597582131 816183074450 :=
  jump_cert (n := 116597582130) (x := 816183074683) state_146 (by decide) (by decide) (by decide)

theorem prime_41131 : Nat.Prime 41131 := by
  apply lucas_primality 41131 (10 : ZMod 41131)
  · change (10 : ZMod 41131)^41130 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (41131-1) [2, 3, 3, 5, 457] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_457 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 457 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 41131)^20565 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 41131)^13710 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 41131)^8226 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 41131)^90 ≠ 1
      reduce_mod_char; decide


theorem prime_3125957 : Nat.Prime 3125957 := by
  apply lucas_primality 3125957 (2 : ZMod 3125957)
  · change (2 : ZMod 3125957)^3125956 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3125957-1) [2, 2, 19, 41131] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_41131 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 41131 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 3125957)^1562978 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3125957)^164524 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3125957)^76 ≠ 1
      reduce_mod_char; decide


theorem prime_1213 : Nat.Prime 1213 := by norm_num

theorem prime_696263 : Nat.Prime 696263 := by
  apply lucas_primality 696263 (5 : ZMod 696263)
  · change (5 : ZMod 696263)^696262 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (696263-1) [2, 7, 41, 1213] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_41 (Factorization.mul prime_1213 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 41 ∨ q = 1213 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 696263)^348131 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 696263)^99466 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 696263)^16982 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 696263)^574 ≠ 1
      reduce_mod_char; decide


theorem state_148 : Certified 116597582133 816183074448 :=
  skip_cert (n := 116597582131) (x := 816183074450) (t := 2) state_147 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_696263 (Factorization.mul prime_3125957 Factorization.one))) (by decide)

theorem state_149 : Certified 116597582134 816183074445 :=
  jump_cert (n := 116597582133) (x := 816183074448) state_148 (by decide) (by decide) (by decide)

theorem prime_389 : Nat.Prime 389 := by norm_num

theorem prime_119417 : Nat.Prime 119417 := by
  apply lucas_primality 119417 (3 : ZMod 119417)
  · change (3 : ZMod 119417)^119416 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (119417-1) [2, 2, 2, 11, 23, 59] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_23 (Factorization.mul prime_59 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 23 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 119417)^59708 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 119417)^10856 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 119417)^5192 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 119417)^2024 ≠ 1
      reduce_mod_char; decide


theorem prime_6687353 : Nat.Prime 6687353 := by
  apply lucas_primality 6687353 (3 : ZMod 6687353)
  · change (3 : ZMod 6687353)^6687352 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6687353-1) [2, 2, 2, 7, 119417] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_119417 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 119417 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 6687353)^3343676 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6687353)^955336 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6687353)^56 ≠ 1
      reduce_mod_char; decide


theorem prime_16785256031 : Nat.Prime 16785256031 := by
  apply lucas_primality 16785256031 (11 : ZMod 16785256031)
  · change (11 : ZMod 16785256031)^16785256030 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16785256031-1) [2, 5, 251, 6687353] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_251 (Factorization.mul prime_6687353 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 251 ∨ q = 6687353 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 16785256031)^8392628015 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 16785256031)^3357051206 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 16785256031)^66873530 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 16785256031)^2510 ≠ 1
      reduce_mod_char; decide


theorem state_150 : Certified 116597582412 816183074167 :=
  skip_cert (n := 116597582134) (x := 816183074445) (t := 278) state_149 (by decide) (by decide) (Factorization.mul prime_389 (Factorization.mul prime_16785256031 Factorization.one)) (by decide)

theorem state_151 : Certified 116597582413 816183073778 :=
  jump_cert (n := 116597582412) (x := 816183074167) state_150 (by decide) (by decide) (by decide)

theorem prime_18061 : Nat.Prime 18061 := by
  apply lucas_primality 18061 (6 : ZMod 18061)
  · change (6 : ZMod 18061)^18060 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (18061-1) [2, 2, 3, 5, 7, 43] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_43 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 43 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 18061)^9030 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 18061)^6020 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 18061)^3612 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 18061)^2580 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 18061)^420 ≠ 1
      reduce_mod_char; decide


theorem prime_3035548393 : Nat.Prime 3035548393 := by
  apply lucas_primality 3035548393 (5 : ZMod 3035548393)
  · change (5 : ZMod 3035548393)^3035548392 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3035548393-1) [2, 2, 2, 3, 47, 149, 18061] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_47 (Factorization.mul prime_149 (Factorization.mul prime_18061 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 47 ∨ q = 149 ∨ q = 18061 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 3035548393)^1517774196 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3035548393)^1011849464 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3035548393)^64586136 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3035548393)^20372808 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3035548393)^168072 ≠ 1
      reduce_mod_char; decide


theorem prime_239 : Nat.Prime 239 := by norm_num

theorem state_152 : Certified 116597582415 816183073776 :=
  skip_cert (n := 116597582413) (x := 816183073778) (t := 2) state_151 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_239 (Factorization.mul prime_3035548393 Factorization.one)))) (by decide)

theorem state_153 : Certified 116597582416 816183073773 :=
  jump_cert (n := 116597582415) (x := 816183073776) state_152 (by decide) (by decide) (by decide)

theorem prime_223 : Nat.Prime 223 := by norm_num

theorem prime_6691 : Nat.Prime 6691 := by
  apply lucas_primality 6691 (2 : ZMod 6691)
  · change (2 : ZMod 6691)^6690 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6691-1) [2, 3, 5, 223] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_223 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 223 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 6691)^3345 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6691)^2230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6691)^1338 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6691)^30 ≠ 1
      reduce_mod_char; decide


theorem prime_20330371 : Nat.Prime 20330371 := by
  apply lucas_primality 20330371 (3 : ZMod 20330371)
  · change (3 : ZMod 20330371)^20330370 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20330371-1) [2, 3, 3, 5, 397, 569] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_397 (Factorization.mul prime_569 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 397 ∨ q = 569 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 20330371)^10165185 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20330371)^6776790 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20330371)^4066074 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20330371)^51210 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20330371)^35730 ≠ 1
      reduce_mod_char; decide


theorem prime_6529464593329 : Nat.Prime 6529464593329 := by
  apply lucas_primality 6529464593329 (11 : ZMod 6529464593329)
  · change (11 : ZMod 6529464593329)^6529464593328 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6529464593329-1) [2, 2, 2, 2, 3, 6691, 20330371] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_6691 (Factorization.mul prime_20330371 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 6691 ∨ q = 20330371 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 6529464593329)^3264732296664 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 6529464593329)^2176488197776 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 6529464593329)^975857808 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 6529464593329)^321168 ≠ 1
      reduce_mod_char; decide


theorem state_154 : Certified 932780656189 0 :=
  skip_cert (n := 116597582416) (x := 816183073773) (t := 816183073773) state_153 (by decide) (by decide) (Factorization.mul prime_6529464593329 Factorization.one) (by decide)

theorem state_155 : Certified 932780656190 6529464593329 :=
  restart_cert (n := 932780656189) state_154 (by decide) (fun _ => prime_6529464593329)

theorem prime_211 : Nat.Prime 211 := by norm_num

theorem prime_28697 : Nat.Prime 28697 := by
  apply lucas_primality 28697 (3 : ZMod 28697)
  · change (3 : ZMod 28697)^28696 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (28697-1) [2, 2, 2, 17, 211] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_211 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 211 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 28697)^14348 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 28697)^1688 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 28697)^136 ≠ 1
      reduce_mod_char; decide


theorem prime_4567 : Nat.Prime 4567 := by norm_num

theorem prime_18269 : Nat.Prime 18269 := by
  apply lucas_primality 18269 (2 : ZMod 18269)
  · change (2 : ZMod 18269)^18268 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (18269-1) [2, 2, 4567] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_4567 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 4567 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 18269)^9134 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18269)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_606750029 : Nat.Prime 606750029 := by
  apply lucas_primality 606750029 (2 : ZMod 606750029)
  · change (2 : ZMod 606750029)^606750028 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (606750029-1) [2, 2, 19, 19, 23, 18269] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_19 (Factorization.mul prime_23 (Factorization.mul prime_18269 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 23 ∨ q = 18269 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 606750029)^303375014 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 606750029)^31934212 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 606750029)^26380436 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 606750029)^33212 ≠ 1
      reduce_mod_char; decide


theorem state_156 : Certified 932780656191 6529464593328 :=
  skip_cert (n := 932780656190) (x := 6529464593329) (t := 1) state_155 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_28697 (Factorization.mul prime_606750029 Factorization.one))) (by decide)

theorem state_157 : Certified 932780656192 6529464593325 :=
  jump_cert (n := 932780656191) (x := 6529464593328) state_156 (by decide) (by decide) (by decide)

theorem state_158 : Certified 932780656193 6529464593300 :=
  jump_cert (n := 932780656192) (x := 6529464593325) state_157 (by decide) (by decide) (by decide)

theorem prime_2689 : Nat.Prime 2689 := by norm_num

theorem prime_3637 : Nat.Prime 3637 := by norm_num

theorem prime_581921 : Nat.Prime 581921 := by
  apply lucas_primality 581921 (3 : ZMod 581921)
  · change (3 : ZMod 581921)^581920 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (581921-1) [2, 2, 2, 2, 2, 5, 3637] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_3637 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 3637 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 581921)^290960 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 581921)^116384 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 581921)^160 ≠ 1
      reduce_mod_char; decide


theorem prime_1163843 : Nat.Prime 1163843 := by
  apply lucas_primality 1163843 (2 : ZMod 1163843)
  · change (2 : ZMod 1163843)^1163842 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1163843-1) [2, 581921] := (Factorization.mul prime_2 (Factorization.mul prime_581921 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 581921 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 1163843)^581921 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1163843)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_1669 : Nat.Prime 1669 := by norm_num

theorem prime_16691 : Nat.Prime 16691 := by
  apply lucas_primality 16691 (6 : ZMod 16691)
  · change (6 : ZMod 16691)^16690 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16691-1) [2, 5, 1669] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_1669 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 1669 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 16691)^8345 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 16691)^3338 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 16691)^10 ≠ 1
      reduce_mod_char; decide


theorem state_159 : Certified 932780656522 6529464592971 :=
  skip_cert (n := 932780656193) (x := 6529464593300) (t := 329) state_158 (by decide) (by decide) (Factorization.mul prime_2689 (Factorization.mul prime_16691 (Factorization.mul prime_1163843 Factorization.one))) (by decide)

theorem state_160 : Certified 932780656523 6529464590282 :=
  jump_cert (n := 932780656522) (x := 6529464592971) state_159 (by decide) (by decide) (by decide)

theorem prime_193 : Nat.Prime 193 := by norm_num

theorem prime_13217 : Nat.Prime 13217 := by
  apply lucas_primality 13217 (3 : ZMod 13217)
  · change (3 : ZMod 13217)^13216 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13217-1) [2, 2, 2, 2, 2, 7, 59] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_59 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 13217)^6608 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 13217)^1888 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 13217)^224 ≠ 1
      reduce_mod_char; decide


theorem prime_1607055031 : Nat.Prime 1607055031 := by
  apply lucas_primality 1607055031 (3 : ZMod 1607055031)
  · change (3 : ZMod 1607055031)^1607055030 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1607055031-1) [2, 3, 3, 5, 7, 193, 13217] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_193 (Factorization.mul prime_13217 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 193 ∨ q = 13217 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1607055031)^803527515 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1607055031)^535685010 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1607055031)^321411006 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1607055031)^229579290 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1607055031)^8326710 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1607055031)^121590 ≠ 1
      reduce_mod_char; decide


theorem prime_3072689219273 : Nat.Prime 3072689219273 := by
  apply lucas_primality 3072689219273 (3 : ZMod 3072689219273)
  · change (3 : ZMod 3072689219273)^3072689219272 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3072689219273-1) [2, 2, 2, 239, 1607055031] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_239 (Factorization.mul prime_1607055031 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 239 ∨ q = 1607055031 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 3072689219273)^1536344609636 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3072689219273)^12856440248 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3072689219273)^1912 ≠ 1
      reduce_mod_char; decide


theorem state_161 : Certified 932780656532 6529464590273 :=
  skip_cert (n := 932780656523) (x := 6529464590282) (t := 9) state_160 (by decide) (by decide) (Factorization.mul prime_17 (Factorization.mul prime_3072689219273 Factorization.one)) (by decide)

theorem state_162 : Certified 932780656533 6529464590256 :=
  jump_cert (n := 932780656532) (x := 6529464590273) state_161 (by decide) (by decide) (by decide)

theorem state_163 : Certified 932780656534 6529464590247 :=
  jump_cert (n := 932780656533) (x := 6529464590256) state_162 (by decide) (by decide) (by decide)

theorem prime_881 : Nat.Prime 881 := by norm_num

theorem prime_1601 : Nat.Prime 1601 := by norm_num

theorem prime_704441 : Nat.Prime 704441 := by
  apply lucas_primality 704441 (3 : ZMod 704441)
  · change (3 : ZMod 704441)^704440 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (704441-1) [2, 2, 2, 5, 11, 1601] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_1601 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 1601 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 704441)^352220 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 704441)^140888 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 704441)^64040 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 704441)^440 ≠ 1
      reduce_mod_char; decide


theorem prime_25359877 : Nat.Prime 25359877 := by
  apply lucas_primality 25359877 (2 : ZMod 25359877)
  · change (2 : ZMod 25359877)^25359876 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (25359877-1) [2, 2, 3, 3, 704441] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_704441 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 704441 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 25359877)^12679938 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 25359877)^8453292 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 25359877)^36 ≠ 1
      reduce_mod_char; decide


theorem prime_312788722919 : Nat.Prime 312788722919 := by
  apply lucas_primality 312788722919 (7 : ZMod 312788722919)
  · change (7 : ZMod 312788722919)^312788722918 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (312788722919-1) [2, 7, 881, 25359877] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_881 (Factorization.mul prime_25359877 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 881 ∨ q = 25359877 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 312788722919)^156394361459 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 312788722919)^44684103274 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 312788722919)^355038278 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 312788722919)^12334 ≠ 1
      reduce_mod_char; decide


theorem state_164 : Certified 932780656661 6529464590120 :=
  skip_cert (n := 932780656534) (x := 6529464590247) (t := 127) state_163 (by decide) (by decide) (Factorization.mul prime_167 (Factorization.mul prime_312788722919 Factorization.one)) (by decide)

theorem state_165 : Certified 932780656662 6529464589953 :=
  jump_cert (n := 932780656661) (x := 6529464590120) state_164 (by decide) (by decide) (by decide)

theorem state_166 : Certified 932780656663 6529464589950 :=
  jump_cert (n := 932780656662) (x := 6529464589953) state_165 (by decide) (by decide) (by decide)

theorem prime_179 : Nat.Prime 179 := by norm_num

theorem prime_21377 : Nat.Prime 21377 := by
  apply lucas_primality 21377 (3 : ZMod 21377)
  · change (3 : ZMod 21377)^21376 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21377-1) [2, 2, 2, 2, 2, 2, 2, 167] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_167 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 167 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 21377)^10688 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 21377)^128 ≠ 1
      reduce_mod_char; decide


theorem prime_1154359 : Nat.Prime 1154359 := by
  apply lucas_primality 1154359 (3 : ZMod 1154359)
  · change (3 : ZMod 1154359)^1154358 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1154359-1) [2, 3, 3, 3, 21377] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_21377 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 21377 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 1154359)^577179 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1154359)^384786 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1154359)^54 ≠ 1
      reduce_mod_char; decide


theorem prime_8678470963 : Nat.Prime 8678470963 := by
  apply lucas_primality 8678470963 (2 : ZMod 8678470963)
  · change (2 : ZMod 8678470963)^8678470962 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8678470963-1) [2, 3, 7, 179, 1154359] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_179 (Factorization.mul prime_1154359 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 179 ∨ q = 1154359 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 8678470963)^4339235481 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8678470963)^2892823654 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8678470963)^1239781566 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8678470963)^48483078 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8678470963)^7518 ≠ 1
      reduce_mod_char; decide


theorem state_167 : Certified 932780656666 6529464589947 :=
  skip_cert (n := 932780656663) (x := 6529464589950) (t := 3) state_166 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_463 (Factorization.mul prime_8678470963 Factorization.one))) (by decide)

theorem state_168 : Certified 932780656667 6529464589934 :=
  jump_cert (n := 932780656666) (x := 6529464589947) state_167 (by decide) (by decide) (by decide)

theorem prime_4519 : Nat.Prime 4519 := by norm_num

theorem prime_17713 : Nat.Prime 17713 := by
  apply lucas_primality 17713 (7 : ZMod 17713)
  · change (7 : ZMod 17713)^17712 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (17713-1) [2, 2, 2, 2, 3, 3, 3, 41] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_41 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 41 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 17713)^8856 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 17713)^5904 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 17713)^432 ≠ 1
      reduce_mod_char; decide


theorem state_169 : Certified 932780656668 6529464589933 :=
  skip_cert (n := 932780656667) (x := 6529464589934) (t := 1) state_168 (by decide) (by decide) (Factorization.mul prime_17 (Factorization.mul prime_23 (Factorization.mul prime_1669 (Factorization.mul prime_4519 (Factorization.mul prime_17713 Factorization.one))))) (by decide)

theorem state_170 : Certified 932780656669 6529464589916 :=
  jump_cert (n := 932780656668) (x := 6529464589933) state_169 (by decide) (by decide) (by decide)

theorem prime_60889 : Nat.Prime 60889 := by
  apply lucas_primality 60889 (21 : ZMod 60889)
  · change (21 : ZMod 60889)^60888 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (60889-1) [2, 2, 2, 3, 43, 59] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_43 (Factorization.mul prime_59 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 43 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (21 : ZMod 60889)^30444 ≠ 1
      reduce_mod_char; decide
    · change (21 : ZMod 60889)^20296 ≠ 1
      reduce_mod_char; decide
    · change (21 : ZMod 60889)^1416 ≠ 1
      reduce_mod_char; decide
    · change (21 : ZMod 60889)^1032 ≠ 1
      reduce_mod_char; decide


theorem prime_18997369 : Nat.Prime 18997369 := by
  apply lucas_primality 18997369 (7 : ZMod 18997369)
  · change (7 : ZMod 18997369)^18997368 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (18997369-1) [2, 2, 2, 3, 13, 60889] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_60889 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 60889 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 18997369)^9498684 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 18997369)^6332456 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 18997369)^1461336 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 18997369)^312 ≠ 1
      reduce_mod_char; decide


theorem prime_8111 : Nat.Prime 8111 := by
  apply lucas_primality 8111 (11 : ZMod 8111)
  · change (11 : ZMod 8111)^8110 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8111-1) [2, 5, 811] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_811 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 811 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (11 : ZMod 8111)^4055 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 8111)^1622 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 8111)^10 ≠ 1
      reduce_mod_char; decide


theorem state_171 : Certified 932780656671 6529464589914 :=
  skip_cert (n := 932780656669) (x := 6529464589916) (t := 2) state_170 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_113 (Factorization.mul prime_8111 (Factorization.mul prime_18997369 Factorization.one)))) (by decide)

theorem state_172 : Certified 932780656672 6529464589911 :=
  jump_cert (n := 932780656671) (x := 6529464589914) state_171 (by decide) (by decide) (by decide)

theorem prime_6659 : Nat.Prime 6659 := by
  apply lucas_primality 6659 (2 : ZMod 6659)
  · change (2 : ZMod 6659)^6658 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6659-1) [2, 3329] := (Factorization.mul prime_2 (Factorization.mul prime_3329 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3329 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 6659)^3329 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6659)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_74521 : Nat.Prime 74521 := by
  apply lucas_primality 74521 (13 : ZMod 74521)
  · change (13 : ZMod 74521)^74520 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (74521-1) [2, 2, 2, 3, 3, 3, 3, 5, 23] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_23 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 23 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (13 : ZMod 74521)^37260 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 74521)^24840 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 74521)^14904 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 74521)^3240 ≠ 1
      reduce_mod_char; decide


theorem prime_33744003053 : Nat.Prime 33744003053 := by
  apply lucas_primality 33744003053 (2 : ZMod 33744003053)
  · change (2 : ZMod 33744003053)^33744003052 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (33744003053-1) [2, 2, 17, 6659, 74521] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_6659 (Factorization.mul prime_74521 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 6659 ∨ q = 74521 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 33744003053)^16872001526 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 33744003053)^1984941356 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 33744003053)^5067428 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 33744003053)^452812 ≠ 1
      reduce_mod_char; decide


theorem prime_1214784109909 : Nat.Prime 1214784109909 := by
  apply lucas_primality 1214784109909 (2 : ZMod 1214784109909)
  · change (2 : ZMod 1214784109909)^1214784109908 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1214784109909-1) [2, 2, 3, 3, 33744003053] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_33744003053 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 33744003053 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 1214784109909)^607392054954 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1214784109909)^404928036636 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1214784109909)^36 ≠ 1
      reduce_mod_char; decide


theorem state_173 : Certified 932780656709 6529464589874 :=
  skip_cert (n := 932780656672) (x := 6529464589911) (t := 37) state_172 (by decide) (by decide) (Factorization.mul prime_43 (Factorization.mul prime_1214784109909 Factorization.one)) (by decide)

theorem state_174 : Certified 932780656710 6529464589831 :=
  jump_cert (n := 932780656709) (x := 6529464589874) state_173 (by decide) (by decide) (by decide)

theorem prime_6761 : Nat.Prime 6761 := by
  apply lucas_primality 6761 (3 : ZMod 6761)
  · change (3 : ZMod 6761)^6760 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6761-1) [2, 2, 2, 5, 13, 13] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_13 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 13 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 6761)^3380 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6761)^1352 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6761)^520 ≠ 1
      reduce_mod_char; decide


theorem prime_110393609 : Nat.Prime 110393609 := by
  apply lucas_primality 110393609 (3 : ZMod 110393609)
  · change (3 : ZMod 110393609)^110393608 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (110393609-1) [2, 2, 2, 13, 157, 6761] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_157 (Factorization.mul prime_6761 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 157 ∨ q = 6761 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 110393609)^55196804 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 110393609)^8491816 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 110393609)^703144 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 110393609)^16328 ≠ 1
      reduce_mod_char; decide


theorem prime_277 : Nat.Prime 277 := by norm_num

theorem prime_7757 : Nat.Prime 7757 := by
  apply lucas_primality 7757 (2 : ZMod 7757)
  · change (2 : ZMod 7757)^7756 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7757-1) [2, 2, 7, 277] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_277 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 277 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 7757)^3878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7757)^1108 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7757)^28 ≠ 1
      reduce_mod_char; decide


theorem state_175 : Certified 932780656770 6529464589771 :=
  skip_cert (n := 932780656710) (x := 6529464589831) (t := 60) state_174 (by decide) (by decide) (Factorization.mul prime_61 (Factorization.mul prime_7757 (Factorization.mul prime_110393609 Factorization.one))) (by decide)

theorem state_176 : Certified 932780656771 6529464589710 :=
  jump_cert (n := 932780656770) (x := 6529464589771) state_175 (by decide) (by decide) (by decide)

theorem prime_2377 : Nat.Prime 2377 := by norm_num

theorem prime_77380859 : Nat.Prime 77380859 := by
  apply lucas_primality 77380859 (2 : ZMod 77380859)
  · change (2 : ZMod 77380859)^77380858 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (77380859-1) [2, 41, 397, 2377] := (Factorization.mul prime_2 (Factorization.mul prime_41 (Factorization.mul prime_397 (Factorization.mul prime_2377 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 41 ∨ q = 397 ∨ q = 2377 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 77380859)^38690429 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 77380859)^1887338 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 77380859)^194914 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 77380859)^32554 ≠ 1
      reduce_mod_char; decide


theorem prime_1559 : Nat.Prime 1559 := by norm_num

theorem state_177 : Certified 932780656946 6529464589535 :=
  skip_cert (n := 932780656771) (x := 6529464589710) (t := 175) state_176 (by decide) (by decide) (Factorization.mul prime_433 (Factorization.mul prime_1559 (Factorization.mul prime_77380859 Factorization.one))) (by decide)

theorem state_178 : Certified 932780656947 6529464589102 :=
  jump_cert (n := 932780656946) (x := 6529464589535) state_177 (by decide) (by decide) (by decide)

theorem prime_35353 : Nat.Prime 35353 := by
  apply lucas_primality 35353 (5 : ZMod 35353)
  · change (5 : ZMod 35353)^35352 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (35353-1) [2, 2, 2, 3, 3, 491] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_491 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 491 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 35353)^17676 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 35353)^11784 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 35353)^72 ≠ 1
      reduce_mod_char; decide


theorem prime_4001 : Nat.Prime 4001 := by norm_num

theorem prime_72019 : Nat.Prime 72019 := by
  apply lucas_primality 72019 (2 : ZMod 72019)
  · change (2 : ZMod 72019)^72018 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (72019-1) [2, 3, 3, 4001] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_4001 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 4001 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 72019)^36009 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 72019)^24006 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 72019)^18 ≠ 1
      reduce_mod_char; decide


theorem prime_288077 : Nat.Prime 288077 := by
  apply lucas_primality 288077 (2 : ZMod 288077)
  · change (2 : ZMod 288077)^288076 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (288077-1) [2, 2, 72019] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_72019 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 72019 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 288077)^144038 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 288077)^4 ≠ 1
      reduce_mod_char; decide


theorem state_179 : Certified 932780656954 6529464589095 :=
  skip_cert (n := 932780656947) (x := 6529464589102) (t := 7) state_178 (by decide) (by decide) (Factorization.mul prime_23 (Factorization.mul prime_223 (Factorization.mul prime_35353 (Factorization.mul prime_288077 Factorization.one)))) (by decide)

theorem state_180 : Certified 932780656955 6529464588872 :=
  jump_cert (n := 932780656954) (x := 6529464589095) state_179 (by decide) (by decide) (by decide)

theorem prime_73 : Nat.Prime 73 := by norm_num

theorem prime_29347 : Nat.Prime 29347 := by
  apply lucas_primality 29347 (3 : ZMod 29347)
  · change (3 : ZMod 29347)^29346 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (29347-1) [2, 3, 67, 73] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_67 (Factorization.mul prime_73 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 67 ∨ q = 73 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 29347)^14673 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 29347)^9782 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 29347)^438 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 29347)^402 ≠ 1
      reduce_mod_char; decide


theorem prime_117389 : Nat.Prime 117389 := by
  apply lucas_primality 117389 (2 : ZMod 117389)
  · change (2 : ZMod 117389)^117388 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (117389-1) [2, 2, 29347] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_29347 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29347 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 117389)^58694 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 117389)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_1693 : Nat.Prime 1693 := by norm_num

theorem prime_8761 : Nat.Prime 8761 := by
  apply lucas_primality 8761 (23 : ZMod 8761)
  · change (23 : ZMod 8761)^8760 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8761-1) [2, 2, 2, 3, 5, 73] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_73 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 73 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (23 : ZMod 8761)^4380 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 8761)^2920 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 8761)^1752 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 8761)^120 ≠ 1
      reduce_mod_char; decide


theorem prime_52567 : Nat.Prime 52567 := by
  apply lucas_primality 52567 (3 : ZMod 52567)
  · change (3 : ZMod 52567)^52566 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (52567-1) [2, 3, 8761] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_8761 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 8761 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 52567)^26283 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 52567)^17522 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 52567)^6 ≠ 1
      reduce_mod_char; decide


theorem state_181 : Certified 932780656957 6529464588870 :=
  skip_cert (n := 932780656955) (x := 6529464588872) (t := 2) state_180 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_1693 (Factorization.mul prime_52567 (Factorization.mul prime_117389 Factorization.one)))) (by decide)

theorem state_182 : Certified 932780656958 6529464588865 :=
  jump_cert (n := 932780656957) (x := 6529464588870) state_181 (by decide) (by decide) (by decide)

theorem prime_173 : Nat.Prime 173 := by norm_num

theorem prime_13841 : Nat.Prime 13841 := by
  apply lucas_primality 13841 (6 : ZMod 13841)
  · change (6 : ZMod 13841)^13840 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13841-1) [2, 2, 2, 2, 5, 173] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_173 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 173 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 13841)^6920 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 13841)^2768 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 13841)^80 ≠ 1
      reduce_mod_char; decide


theorem prime_110729 : Nat.Prime 110729 := by
  apply lucas_primality 110729 (3 : ZMod 110729)
  · change (3 : ZMod 110729)^110728 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (110729-1) [2, 2, 2, 13841] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13841 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13841 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 110729)^55364 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 110729)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_9965611 : Nat.Prime 9965611 := by
  apply lucas_primality 9965611 (2 : ZMod 9965611)
  · change (2 : ZMod 9965611)^9965610 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9965611-1) [2, 3, 3, 5, 110729] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_110729 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 110729 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 9965611)^4982805 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9965611)^3321870 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9965611)^1993122 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9965611)^90 ≠ 1
      reduce_mod_char; decide


theorem prime_17299 : Nat.Prime 17299 := by
  apply lucas_primality 17299 (2 : ZMod 17299)
  · change (2 : ZMod 17299)^17298 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (17299-1) [2, 3, 3, 31, 31] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_31 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 17299)^8649 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17299)^5766 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17299)^558 ≠ 1
      reduce_mod_char; decide


theorem state_183 : Certified 932780656959 6529464588864 :=
  skip_cert (n := 932780656958) (x := 6529464588865) (t := 1) state_182 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_101 (Factorization.mul prime_17299 (Factorization.mul prime_9965611 Factorization.one)))) (by decide)

theorem state_184 : Certified 932780656960 6529464588861 :=
  jump_cert (n := 932780656959) (x := 6529464588864) state_183 (by decide) (by decide) (by decide)

theorem prime_103 : Nat.Prime 103 := by norm_num

theorem prime_383 : Nat.Prime 383 := by norm_num

theorem prime_2399 : Nat.Prime 2399 := by norm_num

theorem prime_3833 : Nat.Prime 3833 := by norm_num

theorem prime_52235716720753 : Nat.Prime 52235716720753 := by
  apply lucas_primality 52235716720753 (7 : ZMod 52235716720753)
  · change (7 : ZMod 52235716720753)^52235716720752 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (52235716720753-1) [2, 2, 2, 2, 3, 3, 103, 383, 2399, 3833] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_103 (Factorization.mul prime_383 (Factorization.mul prime_2399 (Factorization.mul prime_3833 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 103 ∨ q = 383 ∨ q = 2399 ∨ q = 3833 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 52235716720753)^26117858360376 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 52235716720753)^17411905573584 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 52235716720753)^507142880784 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 52235716720753)^136385683344 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 52235716720753)^21773954448 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 52235716720753)^13627893744 ≠ 1
      reduce_mod_char; decide


theorem state_185 : Certified 7462245245821 0 :=
  skip_cert (n := 932780656960) (x := 6529464588861) (t := 6529464588861) state_184 (by decide) (by decide) (Factorization.mul prime_52235716720753 Factorization.one) (by decide)

theorem state_186 : Certified 7462245245822 52235716720753 :=
  restart_cert (n := 7462245245821) state_185 (by decide) (fun _ => prime_52235716720753)

theorem prime_5653 : Nat.Prime 5653 := by
  apply lucas_primality 5653 (5 : ZMod 5653)
  · change (5 : ZMod 5653)^5652 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5653-1) [2, 2, 3, 3, 157] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_157 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 157 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 5653)^2826 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5653)^1884 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5653)^36 ≠ 1
      reduce_mod_char; decide


theorem prime_22613 : Nat.Prime 22613 := by
  apply lucas_primality 22613 (2 : ZMod 22613)
  · change (2 : ZMod 22613)^22612 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (22613-1) [2, 2, 5653] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5653 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5653 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 22613)^11306 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 22613)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_41593085873 : Nat.Prime 41593085873 := by
  apply lucas_primality 41593085873 (5 : ZMod 41593085873)
  · change (5 : ZMod 41593085873)^41593085872 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (41593085873-1) [2, 2, 2, 2, 13, 37, 239, 22613] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_37 (Factorization.mul prime_239 (Factorization.mul prime_22613 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 37 ∨ q = 239 ∨ q = 22613 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 41593085873)^20796542936 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 41593085873)^3199468144 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 41593085873)^1124137456 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 41593085873)^174029648 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 41593085873)^1839344 ≠ 1
      reduce_mod_char; decide


theorem state_187 : Certified 7462245245823 52235716720752 :=
  skip_cert (n := 7462245245822) (x := 52235716720753) (t := 1) state_186 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_197 (Factorization.mul prime_41593085873 Factorization.one)))) (by decide)

theorem state_188 : Certified 7462245245824 52235716720749 :=
  jump_cert (n := 7462245245823) (x := 52235716720752) state_187 (by decide) (by decide) (by decide)

theorem prime_431 : Nat.Prime 431 := by norm_num

theorem prime_80167 : Nat.Prime 80167 := by
  apply lucas_primality 80167 (3 : ZMod 80167)
  · change (3 : ZMod 80167)^80166 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (80167-1) [2, 3, 31, 431] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_431 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 431 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 80167)^40083 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 80167)^26722 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 80167)^2586 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 80167)^186 ≠ 1
      reduce_mod_char; decide


theorem prime_7696033 : Nat.Prime 7696033 := by
  apply lucas_primality 7696033 (10 : ZMod 7696033)
  · change (10 : ZMod 7696033)^7696032 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7696033-1) [2, 2, 2, 2, 2, 3, 80167] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_80167 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 80167 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (10 : ZMod 7696033)^3848016 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 7696033)^2565344 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 7696033)^96 ≠ 1
      reduce_mod_char; decide


theorem prime_59473 : Nat.Prime 59473 := by
  apply lucas_primality 59473 (10 : ZMod 59473)
  · change (10 : ZMod 59473)^59472 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (59473-1) [2, 2, 2, 2, 3, 3, 7, 59] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_59 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 59473)^29736 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 59473)^19824 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 59473)^8496 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 59473)^1008 ≠ 1
      reduce_mod_char; decide


theorem state_189 : Certified 7462245245825 52235716720748 :=
  skip_cert (n := 7462245245824) (x := 52235716720749) (t := 1) state_188 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_83 (Factorization.mul prime_59473 (Factorization.mul prime_7696033 Factorization.one)))) (by decide)

theorem state_190 : Certified 7462245245826 52235716720737 :=
  jump_cert (n := 7462245245825) (x := 52235716720748) state_189 (by decide) (by decide) (by decide)

theorem state_191 : Certified 7462245245827 52235716720734 :=
  jump_cert (n := 7462245245826) (x := 52235716720737) state_190 (by decide) (by decide) (by decide)

theorem prime_2833 : Nat.Prime 2833 := by norm_num

theorem prime_65599 : Nat.Prime 65599 := by
  apply lucas_primality 65599 (3 : ZMod 65599)
  · change (3 : ZMod 65599)^65598 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (65599-1) [2, 3, 13, 29, 29] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_29 (Factorization.mul prime_29 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 29 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 65599)^32799 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 65599)^21866 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 65599)^5046 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 65599)^2262 ≠ 1
      reduce_mod_char; decide


theorem prime_12292203017 : Nat.Prime 12292203017 := by
  apply lucas_primality 12292203017 (3 : ZMod 12292203017)
  · change (3 : ZMod 12292203017)^12292203016 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12292203017-1) [2, 2, 2, 59, 397, 65599] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_59 (Factorization.mul prime_397 (Factorization.mul prime_65599 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 59 ∨ q = 397 ∨ q = 65599 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 12292203017)^6146101508 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12292203017)^208342424 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12292203017)^30962728 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12292203017)^187384 ≠ 1
      reduce_mod_char; decide


theorem prime_417885733765933 : Nat.Prime 417885733765933 := by
  apply lucas_primality 417885733765933 (2 : ZMod 417885733765933)
  · change (2 : ZMod 417885733765933)^417885733765932 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (417885733765933-1) [2, 2, 3, 2833, 12292203017] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2833 (Factorization.mul prime_12292203017 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2833 ∨ q = 12292203017 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 417885733765933)^208942866882966 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 417885733765933)^139295244588644 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 417885733765933)^147506436204 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 417885733765933)^33996 ≠ 1
      reduce_mod_char; decide


theorem state_192 : Certified 59697961966561 0 :=
  skip_cert (n := 7462245245827) (x := 52235716720734) (t := 52235716720734) state_191 (by decide) (by decide) (Factorization.mul prime_417885733765933 Factorization.one) (by decide)

theorem state_193 : Certified 59697961966562 417885733765933 :=
  restart_cert (n := 59697961966561) state_192 (by decide) (fun _ => prime_417885733765933)

theorem prime_79801 : Nat.Prime 79801 := by
  apply lucas_primality 79801 (23 : ZMod 79801)
  · change (23 : ZMod 79801)^79800 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (79801-1) [2, 2, 2, 3, 5, 5, 7, 19] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_19 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (23 : ZMod 79801)^39900 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 79801)^26600 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 79801)^15960 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 79801)^11400 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 79801)^4200 ≠ 1
      reduce_mod_char; decide


theorem prime_85009 : Nat.Prime 85009 := by
  apply lucas_primality 85009 (13 : ZMod 85009)
  · change (13 : ZMod 85009)^85008 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (85009-1) [2, 2, 2, 2, 3, 7, 11, 23] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_23 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 23 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 85009)^42504 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 85009)^28336 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 85009)^12144 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 85009)^7728 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 85009)^3696 ≠ 1
      reduce_mod_char; decide


theorem prime_6630703 : Nat.Prime 6630703 := by
  apply lucas_primality 6630703 (3 : ZMod 6630703)
  · change (3 : ZMod 6630703)^6630702 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6630703-1) [2, 3, 13, 85009] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_85009 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 85009 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 6630703)^3315351 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6630703)^2210234 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6630703)^510054 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6630703)^78 ≠ 1
      reduce_mod_char; decide


theorem prime_358057963 : Nat.Prime 358057963 := by
  apply lucas_primality 358057963 (2 : ZMod 358057963)
  · change (2 : ZMod 358057963)^358057962 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (358057963-1) [2, 3, 3, 3, 6630703] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_6630703 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 6630703 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 358057963)^179028981 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 358057963)^119352654 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 358057963)^54 ≠ 1
      reduce_mod_char; decide


theorem state_194 : Certified 59697961966563 417885733765932 :=
  skip_cert (n := 59697961966562) (x := 417885733765933) (t := 1) state_193 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_79801 (Factorization.mul prime_358057963 Factorization.one))))) (by decide)

theorem state_195 : Certified 59697961966564 417885733765929 :=
  jump_cert (n := 59697961966563) (x := 417885733765932) state_194 (by decide) (by decide) (by decide)

theorem prime_3209 : Nat.Prime 3209 := by norm_num

theorem prime_1597 : Nat.Prime 1597 := by norm_num

theorem prime_15971 : Nat.Prime 15971 := by
  apply lucas_primality 15971 (2 : ZMod 15971)
  · change (2 : ZMod 15971)^15970 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15971-1) [2, 5, 1597] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_1597 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 1597 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 15971)^7985 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15971)^3194 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15971)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_97199507 : Nat.Prime 97199507 := by
  apply lucas_primality 97199507 (2 : ZMod 97199507)
  · change (2 : ZMod 97199507)^97199506 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (97199507-1) [2, 17, 179, 15971] := (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_179 (Factorization.mul prime_15971 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 179 ∨ q = 15971 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 97199507)^48599753 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97199507)^5717618 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97199507)^543014 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97199507)^6086 ≠ 1
      reduce_mod_char; decide


theorem prime_145351559570759 : Nat.Prime 145351559570759 := by
  apply lucas_primality 145351559570759 (11 : ZMod 145351559570759)
  · change (11 : ZMod 145351559570759)^145351559570758 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (145351559570759-1) [2, 233, 3209, 97199507] := (Factorization.mul prime_2 (Factorization.mul prime_233 (Factorization.mul prime_3209 (Factorization.mul prime_97199507 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 233 ∨ q = 3209 ∨ q = 97199507 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 145351559570759)^72675779785379 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 145351559570759)^623826435926 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 145351559570759)^45294970262 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 145351559570759)^1495394 ≠ 1
      reduce_mod_char; decide


theorem state_196 : Certified 59697961966581 417885733765912 :=
  skip_cert (n := 59697961966564) (x := 417885733765929) (t := 17) state_195 (by decide) (by decide) (Factorization.mul prime_23 (Factorization.mul prime_145351559570759 Factorization.one)) (by decide)

theorem state_197 : Certified 59697961966582 417885733765889 :=
  jump_cert (n := 59697961966581) (x := 417885733765912) state_196 (by decide) (by decide) (by decide)

theorem prime_3709 : Nat.Prime 3709 := by norm_num

theorem prime_934669 : Nat.Prime 934669 := by
  apply lucas_primality 934669 (2 : ZMod 934669)
  · change (2 : ZMod 934669)^934668 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (934669-1) [2, 2, 3, 3, 7, 3709] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_3709 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 3709 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 934669)^467334 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 934669)^311556 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 934669)^133524 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 934669)^252 ≠ 1
      reduce_mod_char; decide


theorem prime_17149306813 : Nat.Prime 17149306813 := by
  apply lucas_primality 17149306813 (2 : ZMod 17149306813)
  · change (2 : ZMod 17149306813)^17149306812 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (17149306813-1) [2, 2, 3, 11, 139, 934669] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_139 (Factorization.mul prime_934669 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 139 ∨ q = 934669 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 17149306813)^8574653406 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17149306813)^5716435604 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17149306813)^1559027892 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17149306813)^123376308 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17149306813)^18348 ≠ 1
      reduce_mod_char; decide


theorem prime_3086875226341 : Nat.Prime 3086875226341 := by
  apply lucas_primality 3086875226341 (2 : ZMod 3086875226341)
  · change (2 : ZMod 3086875226341)^3086875226340 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3086875226341-1) [2, 2, 3, 3, 5, 17149306813] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_17149306813 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 17149306813 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 3086875226341)^1543437613170 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3086875226341)^1028958408780 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3086875226341)^617375045268 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3086875226341)^180 ≠ 1
      reduce_mod_char; decide


theorem state_198 : Certified 59697961966584 417885733765887 :=
  skip_cert (n := 59697961966582) (x := 417885733765889) (t := 2) state_197 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_19 (Factorization.mul prime_3086875226341 Factorization.one)))) (by decide)

theorem state_199 : Certified 59697961966585 417885733765884 :=
  jump_cert (n := 59697961966584) (x := 417885733765887) state_198 (by decide) (by decide) (by decide)

theorem prime_154369 : Nat.Prime 154369 := by
  apply lucas_primality 154369 (7 : ZMod 154369)
  · change (7 : ZMod 154369)^154368 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (154369-1) [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 67] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_67 Factorization.one)))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 67 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 154369)^77184 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 154369)^51456 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 154369)^2304 ≠ 1
      reduce_mod_char; decide


theorem prime_53269 : Nat.Prime 53269 := by
  apply lucas_primality 53269 (7 : ZMod 53269)
  · change (7 : ZMod 53269)^53268 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (53269-1) [2, 2, 3, 23, 193] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_193 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 53269)^26634 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 53269)^17756 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 53269)^2316 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 53269)^276 ≠ 1
      reduce_mod_char; decide


theorem prime_2843 : Nat.Prime 2843 := by norm_num

theorem state_200 : Certified 59697961966592 417885733765877 :=
  skip_cert (n := 59697961966585) (x := 417885733765884) (t := 7) state_199 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_13 (Factorization.mul prime_2843 (Factorization.mul prime_53269 (Factorization.mul prime_154369 Factorization.one))))) (by decide)

theorem state_201 : Certified 59697961966593 417885733765864 :=
  jump_cert (n := 59697961966592) (x := 417885733765877) state_200 (by decide) (by decide) (by decide)

theorem prime_13397 : Nat.Prime 13397 := by
  apply lucas_primality 13397 (2 : ZMod 13397)
  · change (2 : ZMod 13397)^13396 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13397-1) [2, 2, 17, 197] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_197 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 197 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 13397)^6698 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13397)^788 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13397)^68 ≠ 1
      reduce_mod_char; decide


theorem prime_509087 : Nat.Prime 509087 := by
  apply lucas_primality 509087 (5 : ZMod 509087)
  · change (5 : ZMod 509087)^509086 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (509087-1) [2, 19, 13397] := (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_13397 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 13397 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 509087)^254543 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 509087)^26794 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 509087)^38 ≠ 1
      reduce_mod_char; decide


theorem prime_49556564929 : Nat.Prime 49556564929 := by
  apply lucas_primality 49556564929 (19 : ZMod 49556564929)
  · change (19 : ZMod 49556564929)^49556564928 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (49556564929-1) [2, 2, 2, 2, 2, 2, 3, 3, 13, 13, 509087] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_13 (Factorization.mul prime_509087 Factorization.one)))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 509087 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (19 : ZMod 49556564929)^24778282464 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 49556564929)^16518854976 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 49556564929)^3812043456 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 49556564929)^97344 ≠ 1
      reduce_mod_char; decide


theorem prime_198226259717 : Nat.Prime 198226259717 := by
  apply lucas_primality 198226259717 (2 : ZMod 198226259717)
  · change (2 : ZMod 198226259717)^198226259716 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (198226259717-1) [2, 2, 49556564929] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_49556564929 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 49556564929 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 198226259717)^99113129858 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 198226259717)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_3373 : Nat.Prime 3373 := by norm_num

theorem state_202 : Certified 59697961966597 417885733765860 :=
  skip_cert (n := 59697961966593) (x := 417885733765864) (t := 4) state_201 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_3373 (Factorization.mul prime_198226259717 Factorization.one))) (by decide)

theorem state_203 : Certified 59697961966598 417885733765855 :=
  jump_cert (n := 59697961966597) (x := 417885733765860) state_202 (by decide) (by decide) (by decide)

theorem prime_20771 : Nat.Prime 20771 := by
  apply lucas_primality 20771 (2 : ZMod 20771)
  · change (2 : ZMod 20771)^20770 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20771-1) [2, 5, 31, 67] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_31 (Factorization.mul prime_67 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 31 ∨ q = 67 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 20771)^10385 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20771)^4154 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20771)^670 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20771)^310 ≠ 1
      reduce_mod_char; decide


theorem prime_872383 : Nat.Prime 872383 := by
  apply lucas_primality 872383 (3 : ZMod 872383)
  · change (3 : ZMod 872383)^872382 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (872383-1) [2, 3, 7, 20771] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_20771 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 20771 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 872383)^436191 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 872383)^290794 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 872383)^124626 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 872383)^42 ≠ 1
      reduce_mod_char; decide


theorem prime_5903 : Nat.Prime 5903 := by
  apply lucas_primality 5903 (5 : ZMod 5903)
  · change (5 : ZMod 5903)^5902 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5903-1) [2, 13, 227] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_227 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 227 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 5903)^2951 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5903)^454 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5903)^26 ≠ 1
      reduce_mod_char; decide


theorem prime_11807 : Nat.Prime 11807 := by
  apply lucas_primality 11807 (5 : ZMod 11807)
  · change (5 : ZMod 11807)^11806 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11807-1) [2, 5903] := (Factorization.mul prime_2 (Factorization.mul prime_5903 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5903 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 11807)^5903 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11807)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_1015403 : Nat.Prime 1015403 := by
  apply lucas_primality 1015403 (2 : ZMod 1015403)
  · change (2 : ZMod 1015403)^1015402 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1015403-1) [2, 43, 11807] := (Factorization.mul prime_2 (Factorization.mul prime_43 (Factorization.mul prime_11807 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 43 ∨ q = 11807 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 1015403)^507701 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1015403)^23614 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1015403)^86 ≠ 1
      reduce_mod_char; decide


theorem prime_65550703335827 : Nat.Prime 65550703335827 := by
  apply lucas_primality 65550703335827 (2 : ZMod 65550703335827)
  · change (2 : ZMod 65550703335827)^65550703335826 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (65550703335827-1) [2, 37, 872383, 1015403] := (Factorization.mul prime_2 (Factorization.mul prime_37 (Factorization.mul prime_872383 (Factorization.mul prime_1015403 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 37 ∨ q = 872383 ∨ q = 1015403 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 65550703335827)^32775351667913 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 65550703335827)^1771640630698 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 65550703335827)^75139822 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 65550703335827)^64556342 ≠ 1
      reduce_mod_char; decide


theorem state_204 : Certified 59697961966599 417885733765854 :=
  skip_cert (n := 59697961966598) (x := 417885733765855) (t := 1) state_203 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_65550703335827 Factorization.one))) (by decide)

theorem state_205 : Certified 59697961966600 417885733765851 :=
  jump_cert (n := 59697961966599) (x := 417885733765854) state_204 (by decide) (by decide) (by decide)

theorem prime_90353672165599 : Nat.Prime 90353672165599 := by
  apply lucas_primality 90353672165599 (3 : ZMod 90353672165599)
  · change (3 : ZMod 90353672165599)^90353672165598 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (90353672165599-1) [2, 3, 17, 872383, 1015403] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_872383 (Factorization.mul prime_1015403 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 872383 ∨ q = 1015403 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 90353672165599)^45176836082799 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 90353672165599)^30117890721866 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 90353672165599)^5314921892094 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 90353672165599)^103571106 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 90353672165599)^88983066 ≠ 1
      reduce_mod_char; decide


theorem state_206 : Certified 59697961966625 417885733765826 :=
  skip_cert (n := 59697961966600) (x := 417885733765851) (t := 25) state_205 (by decide) (by decide) (Factorization.mul prime_37 (Factorization.mul prime_90353672165599 Factorization.one)) (by decide)

theorem state_207 : Certified 59697961966626 417885733765789 :=
  jump_cert (n := 59697961966625) (x := 417885733765826) state_206 (by decide) (by decide) (by decide)

theorem prime_72661 : Nat.Prime 72661 := by
  apply lucas_primality 72661 (11 : ZMod 72661)
  · change (11 : ZMod 72661)^72660 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (72661-1) [2, 2, 3, 5, 7, 173] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_173 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 173 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 72661)^36330 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 72661)^24220 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 72661)^14532 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 72661)^10380 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 72661)^420 ≠ 1
      reduce_mod_char; decide


theorem prime_1504809311 : Nat.Prime 1504809311 := by
  apply lucas_primality 1504809311 (11 : ZMod 1504809311)
  · change (11 : ZMod 1504809311)^1504809310 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1504809311-1) [2, 5, 19, 109, 72661] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_19 (Factorization.mul prime_109 (Factorization.mul prime_72661 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 19 ∨ q = 109 ∨ q = 72661 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 1504809311)^752404655 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1504809311)^300961862 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1504809311)^79200490 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1504809311)^13805590 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1504809311)^20710 ≠ 1
      reduce_mod_char; decide


theorem state_208 : Certified 59697961966677 417885733765738 :=
  skip_cert (n := 59697961966626) (x := 417885733765789) (t := 51) state_207 (by decide) (by decide) (Factorization.mul prime_53 (Factorization.mul prime_167 (Factorization.mul prime_251 (Factorization.mul prime_1504809311 Factorization.one)))) (by decide)

theorem state_209 : Certified 59697961966678 417885733765685 :=
  jump_cert (n := 59697961966677) (x := 417885733765738) state_208 (by decide) (by decide) (by decide)

theorem prime_1367 : Nat.Prime 1367 := by norm_num

theorem prime_13099 : Nat.Prime 13099 := by
  apply lucas_primality 13099 (3 : ZMod 13099)
  · change (3 : ZMod 13099)^13098 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13099-1) [2, 3, 37, 59] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_37 (Factorization.mul prime_59 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 37 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 13099)^6549 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 13099)^4366 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 13099)^354 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 13099)^222 ≠ 1
      reduce_mod_char; decide


theorem prime_9347105827 : Nat.Prime 9347105827 := by
  apply lucas_primality 9347105827 (2 : ZMod 9347105827)
  · change (2 : ZMod 9347105827)^9347105826 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9347105827-1) [2, 3, 3, 29, 1367, 13099] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_29 (Factorization.mul prime_1367 (Factorization.mul prime_13099 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 1367 ∨ q = 13099 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 9347105827)^4673552913 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9347105827)^3115701942 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9347105827)^322313994 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9347105827)^6837678 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9347105827)^713574 ≠ 1
      reduce_mod_char; decide


theorem prime_93471058271 : Nat.Prime 93471058271 := by
  apply lucas_primality 93471058271 (17 : ZMod 93471058271)
  · change (17 : ZMod 93471058271)^93471058270 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (93471058271-1) [2, 5, 9347105827] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_9347105827 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 9347105827 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (17 : ZMod 93471058271)^46735529135 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 93471058271)^18694211654 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 93471058271)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_560826349627 : Nat.Prime 560826349627 := by
  apply lucas_primality 560826349627 (2 : ZMod 560826349627)
  · change (2 : ZMod 560826349627)^560826349626 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (560826349627-1) [2, 3, 93471058271] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_93471058271 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 93471058271 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 560826349627)^280413174813 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 560826349627)^186942116542 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 560826349627)^6 ≠ 1
      reduce_mod_char; decide


theorem state_210 : Certified 59697961966680 417885733765683 :=
  skip_cert (n := 59697961966678) (x := 417885733765685) (t := 2) state_209 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_1987 (Factorization.mul prime_560826349627 Factorization.one))) (by decide)

theorem state_211 : Certified 59697961966681 417885733765680 :=
  jump_cert (n := 59697961966680) (x := 417885733765683) state_210 (by decide) (by decide) (by decide)

theorem prime_3911 : Nat.Prime 3911 := by norm_num

theorem prime_7823 : Nat.Prime 7823 := by
  apply lucas_primality 7823 (5 : ZMod 7823)
  · change (5 : ZMod 7823)^7822 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7823-1) [2, 3911] := (Factorization.mul prime_2 (Factorization.mul prime_3911 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3911 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 7823)^3911 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7823)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_15647 : Nat.Prime 15647 := by
  apply lucas_primality 15647 (5 : ZMod 15647)
  · change (5 : ZMod 15647)^15646 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15647-1) [2, 7823] := (Factorization.mul prime_2 (Factorization.mul prime_7823 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7823 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 15647)^7823 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15647)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_66569 : Nat.Prime 66569 := by
  apply lucas_primality 66569 (3 : ZMod 66569)
  · change (3 : ZMod 66569)^66568 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (66569-1) [2, 2, 2, 53, 157] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_53 (Factorization.mul prime_157 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 53 ∨ q = 157 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 66569)^33284 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 66569)^1256 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 66569)^424 ≠ 1
      reduce_mod_char; decide


theorem prime_16665682289 : Nat.Prime 16665682289 := by
  apply lucas_primality 16665682289 (3 : ZMod 16665682289)
  · change (3 : ZMod 16665682289)^16665682288 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16665682289-1) [2, 2, 2, 2, 15647, 66569] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_15647 (Factorization.mul prime_66569 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 15647 ∨ q = 66569 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 16665682289)^8332841144 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16665682289)^1065104 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16665682289)^250352 ≠ 1
      reduce_mod_char; decide


theorem prime_97 : Nat.Prime 97 := by norm_num

theorem prime_200597 : Nat.Prime 200597 := by
  apply lucas_primality 200597 (2 : ZMod 200597)
  · change (2 : ZMod 200597)^200596 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (200597-1) [2, 2, 11, 47, 97] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_47 (Factorization.mul prime_97 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 47 ∨ q = 97 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 200597)^100298 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 200597)^18236 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 200597)^4268 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 200597)^2068 ≠ 1
      reduce_mod_char; decide


theorem state_212 : Certified 59697961991619 417885733740742 :=
  skip_cert (n := 59697961966681) (x := 417885733765680) (t := 24938) state_211 (by decide) (by decide) (Factorization.mul prime_200597 (Factorization.mul prime_16665682289 Factorization.one)) (by decide)

theorem state_213 : Certified 59697961991620 417885733540145 :=
  jump_cert (n := 59697961991619) (x := 417885733740742) state_212 (by decide) (by decide) (by decide)

theorem prime_367 : Nat.Prime 367 := by norm_num

theorem prime_3863 : Nat.Prime 3863 := by norm_num

theorem prime_11341769 : Nat.Prime 11341769 := by
  apply lucas_primality 11341769 (3 : ZMod 11341769)
  · change (3 : ZMod 11341769)^11341768 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11341769-1) [2, 2, 2, 367, 3863] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_367 (Factorization.mul prime_3863 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 367 ∨ q = 3863 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 11341769)^5670884 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11341769)^30904 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11341769)^2936 ≠ 1
      reduce_mod_char; decide


theorem prime_349 : Nat.Prime 349 := by norm_num

theorem prime_1117 : Nat.Prime 1117 := by norm_num

theorem prime_6703 : Nat.Prime 6703 := by
  apply lucas_primality 6703 (5 : ZMod 6703)
  · change (5 : ZMod 6703)^6702 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6703-1) [2, 3, 1117] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1117 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1117 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 6703)^3351 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6703)^2234 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6703)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_281527 : Nat.Prime 281527 := by
  apply lucas_primality 281527 (7 : ZMod 281527)
  · change (7 : ZMod 281527)^281526 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (281527-1) [2, 3, 7, 6703] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_6703 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 6703 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 281527)^140763 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 281527)^93842 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 281527)^40218 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 281527)^42 ≠ 1
      reduce_mod_char; decide


theorem state_214 : Certified 59697961991622 417885733540143 :=
  skip_cert (n := 59697961991620) (x := 417885733540145) (t := 2) state_213 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_349 (Factorization.mul prime_281527 (Factorization.mul prime_11341769 Factorization.one)))) (by decide)

theorem state_215 : Certified 59697961991623 417885733540140 :=
  jump_cert (n := 59697961991622) (x := 417885733540143) state_214 (by decide) (by decide) (by decide)

theorem prime_73009 : Nat.Prime 73009 := by
  apply lucas_primality 73009 (7 : ZMod 73009)
  · change (7 : ZMod 73009)^73008 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (73009-1) [2, 2, 2, 2, 3, 3, 3, 13, 13] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_13 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 73009)^36504 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 73009)^24336 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 73009)^5616 ≠ 1
      reduce_mod_char; decide


theorem prime_761 : Nat.Prime 761 := by norm_num

theorem prime_4018081 : Nat.Prime 4018081 := by
  apply lucas_primality 4018081 (13 : ZMod 4018081)
  · change (13 : ZMod 4018081)^4018080 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4018081-1) [2, 2, 2, 2, 2, 3, 5, 11, 761] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_761 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 761 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 4018081)^2009040 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 4018081)^1339360 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 4018081)^803616 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 4018081)^365280 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 4018081)^5280 ≠ 1
      reduce_mod_char; decide


theorem prime_112506269 : Nat.Prime 112506269 := by
  apply lucas_primality 112506269 (3 : ZMod 112506269)
  · change (3 : ZMod 112506269)^112506268 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (112506269-1) [2, 2, 7, 4018081] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_4018081 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 4018081 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 112506269)^56253134 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 112506269)^16072324 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 112506269)^28 ≠ 1
      reduce_mod_char; decide


theorem state_216 : Certified 59697961991631 417885733540132 :=
  skip_cert (n := 59697961991623) (x := 417885733540140) (t := 8) state_215 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_37 (Factorization.mul prime_73009 (Factorization.mul prime_112506269 Factorization.one)))) (by decide)

theorem state_217 : Certified 59697961991632 417885733540121 :=
  jump_cert (n := 59697961991631) (x := 417885733540132) state_216 (by decide) (by decide) (by decide)

theorem prime_41190284477 : Nat.Prime 41190284477 := by
  apply lucas_primality 41190284477 (2 : ZMod 41190284477)
  · change (2 : ZMod 41190284477)^41190284476 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (41190284477-1) [2, 2, 11, 97, 277, 34841] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_97 (Factorization.mul prime_277 (Factorization.mul prime_34841 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 97 ∨ q = 277 ∨ q = 34841 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 41190284477)^20595142238 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 41190284477)^3744571316 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 41190284477)^424642108 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 41190284477)^148701388 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 41190284477)^1182236 ≠ 1
      reduce_mod_char; decide


theorem prime_1114361956240759 : Nat.Prime 1114361956240759 := by
  apply lucas_primality 1114361956240759 (3 : ZMod 1114361956240759)
  · change (3 : ZMod 1114361956240759)^1114361956240758 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1114361956240759-1) [2, 3, 3, 3, 3, 167, 41190284477] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_167 (Factorization.mul prime_41190284477 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 167 ∨ q = 41190284477 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 1114361956240759)^557180978120379 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1114361956240759)^371453985413586 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1114361956240759)^6672826085274 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1114361956240759)^27054 ≠ 1
      reduce_mod_char; decide


theorem state_218 : Certified 59697961991634 417885733540119 :=
  skip_cert (n := 59697961991632) (x := 417885733540121) (t := 2) state_217 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_1114361956240759 Factorization.one)) (by decide)

theorem state_219 : Certified 59697961991635 417885733540116 :=
  jump_cert (n := 59697961991634) (x := 417885733540119) state_218 (by decide) (by decide) (by decide)

theorem prime_3769 : Nat.Prime 3769 := by norm_num

theorem prime_128147 : Nat.Prime 128147 := by
  apply lucas_primality 128147 (2 : ZMod 128147)
  · change (2 : ZMod 128147)^128146 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (128147-1) [2, 17, 3769] := (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_3769 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 3769 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 128147)^64073 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 128147)^7538 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 128147)^34 ≠ 1
      reduce_mod_char; decide


theorem prime_607 : Nat.Prime 607 := by norm_num

theorem prime_35687959 : Nat.Prime 35687959 := by
  apply lucas_primality 35687959 (6 : ZMod 35687959)
  · change (6 : ZMod 35687959)^35687958 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (35687959-1) [2, 3, 41, 239, 607] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_41 (Factorization.mul prime_239 (Factorization.mul prime_607 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 41 ∨ q = 239 ∨ q = 607 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 35687959)^17843979 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 35687959)^11895986 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 35687959)^870438 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 35687959)^149322 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 35687959)^58794 ≠ 1
      reduce_mod_char; decide


theorem state_220 : Certified 59697961991650 417885733540101 :=
  skip_cert (n := 59697961991635) (x := 417885733540116) (t := 15) state_219 (by decide) (by decide) (Factorization.mul prime_17 (Factorization.mul prime_43 (Factorization.mul prime_128147 (Factorization.mul prime_35687959 Factorization.one)))) (by decide)

theorem state_221 : Certified 59697961991651 417885733540084 :=
  jump_cert (n := 59697961991650) (x := 417885733540101) state_220 (by decide) (by decide) (by decide)

theorem prime_1997 : Nat.Prime 1997 := by norm_num

theorem prime_95857 : Nat.Prime 95857 := by
  apply lucas_primality 95857 (10 : ZMod 95857)
  · change (10 : ZMod 95857)^95856 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (95857-1) [2, 2, 2, 2, 3, 1997] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1997 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1997 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (10 : ZMod 95857)^47928 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 95857)^31952 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 95857)^48 ≠ 1
      reduce_mod_char; decide


theorem prime_1533713 : Nat.Prime 1533713 := by
  apply lucas_primality 1533713 (3 : ZMod 1533713)
  · change (3 : ZMod 1533713)^1533712 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1533713-1) [2, 2, 2, 2, 95857] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_95857 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 95857 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 1533713)^766856 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1533713)^16 ≠ 1
      reduce_mod_char; decide


theorem prime_1334330311 : Nat.Prime 1334330311 := by
  apply lucas_primality 1334330311 (6 : ZMod 1334330311)
  · change (6 : ZMod 1334330311)^1334330310 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1334330311-1) [2, 3, 5, 29, 1533713] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_29 (Factorization.mul prime_1533713 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 29 ∨ q = 1533713 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 1334330311)^667165155 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 1334330311)^444776770 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 1334330311)^266866062 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 1334330311)^46011390 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 1334330311)^870 ≠ 1
      reduce_mod_char; decide


theorem prime_373 : Nat.Prime 373 := by norm_num

theorem prime_2239 : Nat.Prime 2239 := by norm_num

theorem state_222 : Certified 59697961991652 417885733540083 :=
  skip_cert (n := 59697961991651) (x := 417885733540084) (t := 1) state_221 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_373 (Factorization.mul prime_2239 (Factorization.mul prime_1334330311 Factorization.one)))) (by decide)

theorem state_223 : Certified 59697961991653 417885733540080 :=
  jump_cert (n := 59697961991652) (x := 417885733540083) state_222 (by decide) (by decide) (by decide)

theorem prime_72169 : Nat.Prime 72169 := by
  apply lucas_primality 72169 (7 : ZMod 72169)
  · change (7 : ZMod 72169)^72168 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (72169-1) [2, 2, 2, 3, 31, 97] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_97 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 97 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 72169)^36084 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 72169)^24056 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 72169)^2328 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 72169)^744 ≠ 1
      reduce_mod_char; decide


theorem prime_257 : Nat.Prime 257 := by norm_num

theorem prime_20047 : Nat.Prime 20047 := by
  apply lucas_primality 20047 (3 : ZMod 20047)
  · change (3 : ZMod 20047)^20046 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20047-1) [2, 3, 13, 257] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_257 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 257 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 20047)^10023 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20047)^6682 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20047)^1542 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20047)^78 ≠ 1
      reduce_mod_char; decide


theorem prime_3327803 : Nat.Prime 3327803 := by
  apply lucas_primality 3327803 (2 : ZMod 3327803)
  · change (2 : ZMod 3327803)^3327802 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3327803-1) [2, 83, 20047] := (Factorization.mul prime_2 (Factorization.mul prime_83 (Factorization.mul prime_20047 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 83 ∨ q = 20047 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 3327803)^1663901 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3327803)^40094 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3327803)^166 ≠ 1
      reduce_mod_char; decide


theorem prime_4803284294141 : Nat.Prime 4803284294141 := by
  apply lucas_primality 4803284294141 (3 : ZMod 4803284294141)
  · change (3 : ZMod 4803284294141)^4803284294140 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4803284294141-1) [2, 2, 5, 72169, 3327803] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_72169 (Factorization.mul prime_3327803 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 72169 ∨ q = 3327803 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 4803284294141)^2401642147070 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4803284294141)^960656858828 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4803284294141)^66556060 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4803284294141)^1443380 ≠ 1
      reduce_mod_char; decide


theorem prime_3343085868722137 : Nat.Prime 3343085868722137 := by
  apply lucas_primality 3343085868722137 (7 : ZMod 3343085868722137)
  · change (7 : ZMod 3343085868722137)^3343085868722136 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3343085868722137-1) [2, 2, 2, 3, 29, 4803284294141] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_29 (Factorization.mul prime_4803284294141 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 4803284294141 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 3343085868722137)^1671542934361068 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3343085868722137)^1114361956240712 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3343085868722137)^115278823059384 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3343085868722137)^696 ≠ 1
      reduce_mod_char; decide


theorem state_224 : Certified 477583695531733 0 :=
  skip_cert (n := 59697961991653) (x := 417885733540080) (t := 417885733540080) state_223 (by decide) (by decide) (Factorization.mul prime_3343085868722137 Factorization.one) (by decide)

theorem state_225 : Certified 477583695531734 3343085868722137 :=
  restart_cert (n := 477583695531733) state_224 (by decide) (fun _ => prime_3343085868722137)

theorem prime_1373 : Nat.Prime 1373 := by norm_num

theorem prime_11369 : Nat.Prime 11369 := by
  apply lucas_primality 11369 (3 : ZMod 11369)
  · change (3 : ZMod 11369)^11368 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11369-1) [2, 2, 2, 7, 7, 29] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_29 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 29 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 11369)^5684 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11369)^1624 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11369)^392 ≠ 1
      reduce_mod_char; decide


theorem prime_672619258331 : Nat.Prime 672619258331 := by
  apply lucas_primality 672619258331 (2 : ZMod 672619258331)
  · change (2 : ZMod 672619258331)^672619258330 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (672619258331-1) [2, 5, 31, 139, 1373, 11369] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_31 (Factorization.mul prime_139 (Factorization.mul prime_1373 (Factorization.mul prime_11369 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 31 ∨ q = 139 ∨ q = 1373 ∨ q = 11369 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 672619258331)^336309629165 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 672619258331)^134523851666 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 672619258331)^21697395430 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 672619258331)^4838987470 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 672619258331)^489890210 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 672619258331)^59162570 ≠ 1
      reduce_mod_char; decide


theorem prime_1345238516663 : Nat.Prime 1345238516663 := by
  apply lucas_primality 1345238516663 (5 : ZMod 1345238516663)
  · change (5 : ZMod 1345238516663)^1345238516662 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1345238516663-1) [2, 672619258331] := (Factorization.mul prime_2 (Factorization.mul prime_672619258331 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 672619258331 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 1345238516663)^672619258331 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1345238516663)^2 ≠ 1
      reduce_mod_char; decide


theorem state_226 : Certified 477583695531735 3343085868722136 :=
  skip_cert (n := 477583695531734) (x := 3343085868722137) (t := 1) state_225 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_47 (Factorization.mul prime_47 (Factorization.mul prime_1345238516663 Factorization.one))))) (by decide)

theorem state_227 : Certified 477583695531736 3343085868722133 :=
  jump_cert (n := 477583695531735) (x := 3343085868722136) state_226 (by decide) (by decide) (by decide)

theorem prime_26744686949777089 : Nat.Prime 26744686949777089 := by
  apply lucas_primality 26744686949777089 (7 : ZMod 26744686949777089)
  · change (7 : ZMod 26744686949777089)^26744686949777088 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (26744686949777089-1) [2, 2, 2, 2, 2, 2, 3, 29, 4803284294141] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_29 (Factorization.mul prime_4803284294141 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 4803284294141 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 26744686949777089)^13372343474888544 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 26744686949777089)^8914895649925696 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 26744686949777089)^922230584475072 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 26744686949777089)^5568 ≠ 1
      reduce_mod_char; decide


theorem state_228 : Certified 3820669564253869 0 :=
  skip_cert (n := 477583695531736) (x := 3343085868722133) (t := 3343085868722133) state_227 (by decide) (by decide) (Factorization.mul prime_26744686949777089 Factorization.one) (by decide)

theorem state_229 : Certified 3820669564253870 26744686949777089 :=
  restart_cert (n := 3820669564253869) state_228 (by decide) (fun _ => prime_26744686949777089)

theorem prime_1051 : Nat.Prime 1051 := by norm_num

theorem prime_12613 : Nat.Prime 12613 := by
  apply lucas_primality 12613 (2 : ZMod 12613)
  · change (2 : ZMod 12613)^12612 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12613-1) [2, 2, 3, 1051] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1051 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1051 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 12613)^6306 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12613)^4204 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12613)^12 ≠ 1
      reduce_mod_char; decide


theorem prime_201809 : Nat.Prime 201809 := by
  apply lucas_primality 201809 (3 : ZMod 201809)
  · change (3 : ZMod 201809)^201808 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (201809-1) [2, 2, 2, 2, 12613] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_12613 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 12613 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 201809)^100904 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 201809)^16 ≠ 1
      reduce_mod_char; decide


theorem prime_14530249 : Nat.Prime 14530249 := by
  apply lucas_primality 14530249 (7 : ZMod 14530249)
  · change (7 : ZMod 14530249)^14530248 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14530249-1) [2, 2, 2, 3, 3, 201809] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_201809 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 201809 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 14530249)^7265124 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 14530249)^4843416 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 14530249)^72 ≠ 1
      reduce_mod_char; decide


theorem prime_281 : Nat.Prime 281 := by norm_num

theorem prime_1201 : Nat.Prime 1201 := by norm_num

theorem prime_409026973 : Nat.Prime 409026973 := by
  apply lucas_primality 409026973 (2 : ZMod 409026973)
  · change (2 : ZMod 409026973)^409026972 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (409026973-1) [2, 2, 3, 101, 281, 1201] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_101 (Factorization.mul prime_281 (Factorization.mul prime_1201 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 101 ∨ q = 281 ∨ q = 1201 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 409026973)^204513486 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 409026973)^136342324 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 409026973)^4049772 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 409026973)^1455612 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 409026973)^340572 ≠ 1
      reduce_mod_char; decide


theorem prime_4908323677 : Nat.Prime 4908323677 := by
  apply lucas_primality 4908323677 (5 : ZMod 4908323677)
  · change (5 : ZMod 4908323677)^4908323676 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4908323677-1) [2, 2, 3, 409026973] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_409026973 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 409026973 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 4908323677)^2454161838 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4908323677)^1636107892 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4908323677)^12 ≠ 1
      reduce_mod_char; decide


theorem state_230 : Certified 3820669564253871 26744686949777088 :=
  skip_cert (n := 3820669564253870) (x := 26744686949777089) (t := 1) state_229 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_14530249 (Factorization.mul prime_4908323677 Factorization.one))) (by decide)

theorem state_231 : Certified 3820669564253872 26744686949777085 :=
  jump_cert (n := 3820669564253871) (x := 26744686949777088) state_230 (by decide) (by decide) (by decide)

theorem state_232 : Certified 3820669564253873 26744686949777080 :=
  jump_cert (n := 3820669564253872) (x := 26744686949777085) state_231 (by decide) (by decide) (by decide)

theorem prime_310129 : Nat.Prime 310129 := by
  apply lucas_primality 310129 (11 : ZMod 310129)
  · change (11 : ZMod 310129)^310128 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (310129-1) [2, 2, 2, 2, 3, 7, 13, 71] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_71 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 71 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 310129)^155064 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 310129)^103376 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 310129)^44304 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 310129)^23856 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 310129)^4368 ≠ 1
      reduce_mod_char; decide


theorem prime_3101291 : Nat.Prime 3101291 := by
  apply lucas_primality 3101291 (2 : ZMod 3101291)
  · change (2 : ZMod 3101291)^3101290 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3101291-1) [2, 5, 310129] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_310129 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 310129 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 3101291)^1550645 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3101291)^620258 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3101291)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_1013 : Nat.Prime 1013 := by norm_num

theorem prime_2441 : Nat.Prime 2441 := by norm_num

theorem prime_122051 : Nat.Prime 122051 := by
  apply lucas_primality 122051 (2 : ZMod 122051)
  · change (2 : ZMod 122051)^122050 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (122051-1) [2, 5, 5, 2441] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_2441 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 2441 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 122051)^61025 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 122051)^24410 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 122051)^50 ≠ 1
      reduce_mod_char; decide


theorem prime_741825979 : Nat.Prime 741825979 := by
  apply lucas_primality 741825979 (3 : ZMod 741825979)
  · change (3 : ZMod 741825979)^741825978 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (741825979-1) [2, 3, 1013, 122051] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1013 (Factorization.mul prime_122051 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1013 ∨ q = 122051 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 741825979)^370912989 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 741825979)^247275326 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 741825979)^732306 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 741825979)^6078 ≠ 1
      reduce_mod_char; decide


theorem state_233 : Certified 3820669564253874 26744686949777079 :=
  skip_cert (n := 3820669564253873) (x := 26744686949777080) (t := 1) state_232 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_3101291 (Factorization.mul prime_741825979 Factorization.one)))) (by decide)

theorem state_234 : Certified 3820669564253875 26744686949777076 :=
  jump_cert (n := 3820669564253874) (x := 26744686949777079) state_233 (by decide) (by decide) (by decide)

theorem prime_7177 : Nat.Prime 7177 := by
  apply lucas_primality 7177 (10 : ZMod 7177)
  · change (10 : ZMod 7177)^7176 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7177-1) [2, 2, 2, 3, 13, 23] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_23 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 23 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 7177)^3588 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 7177)^2392 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 7177)^552 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 7177)^312 ≠ 1
      reduce_mod_char; decide


theorem prime_3541 : Nat.Prime 3541 := by norm_num

theorem prime_630299 : Nat.Prime 630299 := by
  apply lucas_primality 630299 (2 : ZMod 630299)
  · change (2 : ZMod 630299)^630298 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (630299-1) [2, 89, 3541] := (Factorization.mul prime_2 (Factorization.mul prime_89 (Factorization.mul prime_3541 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 89 ∨ q = 3541 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 630299)^315149 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 630299)^7082 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 630299)^178 ≠ 1
      reduce_mod_char; decide


theorem prime_5042393 : Nat.Prime 5042393 := by
  apply lucas_primality 5042393 (3 : ZMod 5042393)
  · change (3 : ZMod 5042393)^5042392 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5042393-1) [2, 2, 2, 630299] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_630299 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 630299 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 5042393)^2521196 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5042393)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_3413 : Nat.Prime 3413 := by norm_num

theorem prime_6827 : Nat.Prime 6827 := by
  apply lucas_primality 6827 (2 : ZMod 6827)
  · change (2 : ZMod 6827)^6826 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6827-1) [2, 3413] := (Factorization.mul prime_2 (Factorization.mul prime_3413 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3413 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 6827)^3413 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6827)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_5912183 : Nat.Prime 5912183 := by
  apply lucas_primality 5912183 (5 : ZMod 5912183)
  · change (5 : ZMod 5912183)^5912182 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5912183-1) [2, 433, 6827] := (Factorization.mul prime_2 (Factorization.mul prime_433 (Factorization.mul prime_6827 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 433 ∨ q = 6827 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 5912183)^2956091 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5912183)^13654 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5912183)^866 ≠ 1
      reduce_mod_char; decide


theorem state_235 : Certified 3820669564260148 26744686949770803 :=
  skip_cert (n := 3820669564253875) (x := 26744686949777076) (t := 6273) state_234 (by decide) (by decide) (Factorization.mul prime_7177 (Factorization.mul prime_5042393 (Factorization.mul prime_5912183 Factorization.one))) (by decide)

theorem state_236 : Certified 3820669564260149 26744686949763626 :=
  jump_cert (n := 3820669564260148) (x := 26744686949770803) state_235 (by decide) (by decide) (by decide)

theorem prime_31193 : Nat.Prime 31193 := by
  apply lucas_primality 31193 (5 : ZMod 31193)
  · change (5 : ZMod 31193)^31192 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (31193-1) [2, 2, 2, 7, 557] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_557 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 557 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 31193)^15596 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 31193)^4456 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 31193)^56 ≠ 1
      reduce_mod_char; decide


theorem prime_4179863 : Nat.Prime 4179863 := by
  apply lucas_primality 4179863 (5 : ZMod 4179863)
  · change (5 : ZMod 4179863)^4179862 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4179863-1) [2, 67, 31193] := (Factorization.mul prime_2 (Factorization.mul prime_67 (Factorization.mul prime_31193 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 67 ∨ q = 31193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 4179863)^2089931 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4179863)^62386 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4179863)^134 ≠ 1
      reduce_mod_char; decide


theorem prime_66733 : Nat.Prime 66733 := by
  apply lucas_primality 66733 (2 : ZMod 66733)
  · change (2 : ZMod 66733)^66732 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (66733-1) [2, 2, 3, 67, 83] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_67 (Factorization.mul prime_83 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 67 ∨ q = 83 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 66733)^33366 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 66733)^22244 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 66733)^996 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 66733)^804 ≠ 1
      reduce_mod_char; decide


theorem prime_171770743 : Nat.Prime 171770743 := by
  apply lucas_primality 171770743 (6 : ZMod 171770743)
  · change (6 : ZMod 171770743)^171770742 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (171770743-1) [2, 3, 3, 11, 13, 66733] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_13 (Factorization.mul prime_66733 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 13 ∨ q = 66733 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 171770743)^85885371 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 171770743)^57256914 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 171770743)^15615522 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 171770743)^13213134 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 171770743)^2574 ≠ 1
      reduce_mod_char; decide


theorem prime_1435956346296419 : Nat.Prime 1435956346296419 := by
  apply lucas_primality 1435956346296419 (2 : ZMod 1435956346296419)
  · change (2 : ZMod 1435956346296419)^1435956346296418 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1435956346296419-1) [2, 4179863, 171770743] := (Factorization.mul prime_2 (Factorization.mul prime_4179863 (Factorization.mul prime_171770743 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 4179863 ∨ q = 171770743 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 1435956346296419)^717978173148209 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1435956346296419)^343541486 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1435956346296419)^8359726 ≠ 1
      reduce_mod_char; decide


theorem state_237 : Certified 3820669564260179 26744686949763596 :=
  skip_cert (n := 3820669564260149) (x := 26744686949763626) (t := 30) state_236 (by decide) (by decide) (Factorization.mul prime_149 (Factorization.mul prime_1435956346296419 Factorization.one)) (by decide)

theorem state_238 : Certified 3820669564260180 26744686949763447 :=
  jump_cert (n := 3820669564260179) (x := 26744686949763596) state_237 (by decide) (by decide) (by decide)

theorem state_239 : Certified 3820669564260181 26744686949763444 :=
  jump_cert (n := 3820669564260180) (x := 26744686949763447) state_238 (by decide) (by decide) (by decide)

theorem prime_1265921 : Nat.Prime 1265921 := by
  apply lucas_primality 1265921 (3 : ZMod 1265921)
  · change (3 : ZMod 1265921)^1265920 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1265921-1) [2, 2, 2, 2, 2, 2, 2, 2, 5, 23, 43] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_23 (Factorization.mul prime_43 Factorization.one)))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 23 ∨ q = 43 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 1265921)^632960 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1265921)^253184 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1265921)^55040 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1265921)^29440 ≠ 1
      reduce_mod_char; decide


theorem prime_647 : Nat.Prime 647 := by norm_num

theorem prime_9059 : Nat.Prime 9059 := by
  apply lucas_primality 9059 (2 : ZMod 9059)
  · change (2 : ZMod 9059)^9058 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9059-1) [2, 7, 647] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_647 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 647 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 9059)^4529 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9059)^1294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9059)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_18119 : Nat.Prime 18119 := by
  apply lucas_primality 18119 (17 : ZMod 18119)
  · change (17 : ZMod 18119)^18118 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (18119-1) [2, 9059] := (Factorization.mul prime_2 (Factorization.mul prime_9059 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 9059 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (17 : ZMod 18119)^9059 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 18119)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_312987607 : Nat.Prime 312987607 := by
  apply lucas_primality 312987607 (3 : ZMod 312987607)
  · change (3 : ZMod 312987607)^312987606 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (312987607-1) [2, 3, 2879, 18119] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2879 (Factorization.mul prime_18119 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2879 ∨ q = 18119 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 312987607)^156493803 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 312987607)^104329202 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 312987607)^108714 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 312987607)^17274 ≠ 1
      reduce_mod_char; decide


theorem prime_213957495598165381 : Nat.Prime 213957495598165381 := by
  apply lucas_primality 213957495598165381 (10 : ZMod 213957495598165381)
  · change (10 : ZMod 213957495598165381)^213957495598165380 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (213957495598165381-1) [2, 2, 3, 3, 3, 5, 1265921, 312987607] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_1265921 (Factorization.mul prime_312987607 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 1265921 ∨ q = 312987607 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 213957495598165381)^106978747799082690 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 213957495598165381)^71319165199388460 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 213957495598165381)^42791499119633076 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 213957495598165381)^169013307780 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 213957495598165381)^683597340 ≠ 1
      reduce_mod_char; decide


theorem state_240 : Certified 30565356514023625 0 :=
  skip_cert (n := 3820669564260181) (x := 26744686949763444) (t := 26744686949763444) state_239 (by decide) (by decide) (Factorization.mul prime_213957495598165381 Factorization.one) (by decide)

theorem state_241 : Certified 30565356514023626 213957495598165381 :=
  restart_cert (n := 30565356514023625) state_240 (by decide) (fun _ => prime_213957495598165381)

theorem prime_9157 : Nat.Prime 9157 := by
  apply lucas_primality 9157 (6 : ZMod 9157)
  · change (6 : ZMod 9157)^9156 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9157-1) [2, 2, 3, 7, 109] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_109 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 9157)^4578 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 9157)^3052 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 9157)^1308 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 9157)^84 ≠ 1
      reduce_mod_char; decide


theorem prime_1301 : Nat.Prime 1301 := by norm_num

theorem prime_182141 : Nat.Prime 182141 := by
  apply lucas_primality 182141 (2 : ZMod 182141)
  · change (2 : ZMod 182141)^182140 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (182141-1) [2, 2, 5, 7, 1301] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_1301 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 1301 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 182141)^91070 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 182141)^36428 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 182141)^26020 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 182141)^140 ≠ 1
      reduce_mod_char; decide


theorem state_242 : Certified 30565356514023627 213957495598165380 :=
  skip_cert (n := 30565356514023626) (x := 213957495598165381) (t := 1) state_241 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_179 (Factorization.mul prime_311 (Factorization.mul prime_1229 (Factorization.mul prime_9157 (Factorization.mul prime_182141 Factorization.one))))))) (by decide)

theorem state_243 : Certified 30565356514023628 213957495598165365 :=
  jump_cert (n := 30565356514023627) (x := 213957495598165380) state_242 (by decide) (by decide) (by decide)

theorem prime_12809 : Nat.Prime 12809 := by
  apply lucas_primality 12809 (3 : ZMod 12809)
  · change (3 : ZMod 12809)^12808 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12809-1) [2, 2, 2, 1601] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1601 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1601 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 12809)^6404 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12809)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_40351 : Nat.Prime 40351 := by
  apply lucas_primality 40351 (3 : ZMod 40351)
  · change (3 : ZMod 40351)^40350 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (40351-1) [2, 3, 5, 5, 269] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_269 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 269 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 40351)^20175 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 40351)^13450 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 40351)^8070 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 40351)^150 ≠ 1
      reduce_mod_char; decide


theorem prime_2421061 : Nat.Prime 2421061 := by
  apply lucas_primality 2421061 (2 : ZMod 2421061)
  · change (2 : ZMod 2421061)^2421060 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2421061-1) [2, 2, 3, 5, 40351] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_40351 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 40351 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 2421061)^1210530 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2421061)^807020 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2421061)^484212 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2421061)^60 ≠ 1
      reduce_mod_char; decide


theorem prime_439 : Nat.Prime 439 := by norm_num

theorem prime_3929 : Nat.Prime 3929 := by norm_num

theorem prime_55194593 : Nat.Prime 55194593 := by
  apply lucas_primality 55194593 (3 : ZMod 55194593)
  · change (3 : ZMod 55194593)^55194592 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (55194593-1) [2, 2, 2, 2, 2, 439, 3929] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_439 (Factorization.mul prime_3929 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 439 ∨ q = 3929 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 55194593)^27597296 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 55194593)^125728 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 55194593)^14048 ≠ 1
      reduce_mod_char; decide


theorem state_244 : Certified 30565356514031629 213957495598157364 :=
  skip_cert (n := 30565356514023628) (x := 213957495598165365) (t := 8001) state_243 (by decide) (by decide) (Factorization.mul prime_12809 (Factorization.mul prime_2421061 (Factorization.mul prime_55194593 Factorization.one))) (by decide)

theorem state_245 : Certified 30565356514031630 213957495598144555 :=
  jump_cert (n := 30565356514031629) (x := 213957495598157364) state_244 (by decide) (by decide) (by decide)

theorem prime_229 : Nat.Prime 229 := by norm_num

theorem prime_20611 : Nat.Prime 20611 := by
  apply lucas_primality 20611 (2 : ZMod 20611)
  · change (2 : ZMod 20611)^20610 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20611-1) [2, 3, 3, 5, 229] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_229 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 229 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 20611)^10305 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20611)^6870 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20611)^4122 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20611)^90 ≠ 1
      reduce_mod_char; decide


theorem prime_9433 : Nat.Prime 9433 := by
  apply lucas_primality 9433 (5 : ZMod 9433)
  · change (5 : ZMod 9433)^9432 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9433-1) [2, 2, 2, 3, 3, 131] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_131 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 131 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 9433)^4716 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 9433)^3144 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 9433)^72 ≠ 1
      reduce_mod_char; decide


theorem prime_3339283 : Nat.Prime 3339283 := by
  apply lucas_primality 3339283 (2 : ZMod 3339283)
  · change (2 : ZMod 3339283)^3339282 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3339283-1) [2, 3, 59, 9433] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_59 (Factorization.mul prime_9433 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 59 ∨ q = 9433 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 3339283)^1669641 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3339283)^1113094 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3339283)^56598 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3339283)^354 ≠ 1
      reduce_mod_char; decide


theorem prime_3158961719 : Nat.Prime 3158961719 := by
  apply lucas_primality 3158961719 (7 : ZMod 3158961719)
  · change (7 : ZMod 3158961719)^3158961718 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3158961719-1) [2, 11, 43, 3339283] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_43 (Factorization.mul prime_3339283 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 43 ∨ q = 3339283 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 3158961719)^1579480859 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3158961719)^287178338 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3158961719)^73464226 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 3158961719)^946 ≠ 1
      reduce_mod_char; decide


theorem prime_127 : Nat.Prime 127 := by norm_num

theorem state_246 : Certified 30565356514031631 213957495598144554 :=
  skip_cert (n := 30565356514031630) (x := 213957495598144555) (t := 1) state_245 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_127 (Factorization.mul prime_20611 (Factorization.mul prime_3158961719 Factorization.one)))))) (by decide)

theorem state_247 : Certified 30565356514031632 213957495598144545 :=
  jump_cert (n := 30565356514031631) (x := 213957495598144554) state_246 (by decide) (by decide) (by decide)

theorem state_248 : Certified 30565356514031633 213957495598144540 :=
  jump_cert (n := 30565356514031632) (x := 213957495598144545) state_247 (by decide) (by decide) (by decide)

theorem prime_1951 : Nat.Prime 1951 := by norm_num

theorem prime_11831 : Nat.Prime 11831 := by
  apply lucas_primality 11831 (7 : ZMod 11831)
  · change (7 : ZMod 11831)^11830 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11831-1) [2, 5, 7, 13, 13] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_13 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 13 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 11831)^5915 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 11831)^2366 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 11831)^1690 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 11831)^910 ≠ 1
      reduce_mod_char; decide


theorem prime_94649 : Nat.Prime 94649 := by
  apply lucas_primality 94649 (3 : ZMod 94649)
  · change (3 : ZMod 94649)^94648 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (94649-1) [2, 2, 2, 11831] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11831 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11831 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 94649)^47324 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94649)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_949140173 : Nat.Prime 949140173 := by
  apply lucas_primality 949140173 (2 : ZMod 949140173)
  · change (2 : ZMod 949140173)^949140172 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (949140173-1) [2, 2, 23, 109, 94649] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_23 (Factorization.mul prime_109 (Factorization.mul prime_94649 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 23 ∨ q = 109 ∨ q = 94649 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 949140173)^474570086 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 949140173)^41266964 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 949140173)^8707708 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 949140173)^10028 ≠ 1
      reduce_mod_char; decide


theorem prime_1116188843449 : Nat.Prime 1116188843449 := by
  apply lucas_primality 1116188843449 (17 : ZMod 1116188843449)
  · change (17 : ZMod 1116188843449)^1116188843448 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1116188843449-1) [2, 2, 2, 3, 7, 7, 949140173] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_949140173 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 949140173 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (17 : ZMod 1116188843449)^558094421724 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 1116188843449)^372062947816 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 1116188843449)^159455549064 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 1116188843449)^1176 ≠ 1
      reduce_mod_char; decide


theorem prime_570553321595077739 : Nat.Prime 570553321595077739 := by
  apply lucas_primality 570553321595077739 (2 : ZMod 570553321595077739)
  · change (2 : ZMod 570553321595077739)^570553321595077738 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (570553321595077739-1) [2, 131, 1951, 1116188843449] := (Factorization.mul prime_2 (Factorization.mul prime_131 (Factorization.mul prime_1951 (Factorization.mul prime_1116188843449 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 131 ∨ q = 1951 ∨ q = 1116188843449 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 570553321595077739)^285276660797538869 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 570553321595077739)^4355368867137998 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 570553321595077739)^292441476983638 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 570553321595077739)^511162 ≠ 1
      reduce_mod_char; decide


theorem state_249 : Certified 30565356514031634 213957495598144539 :=
  skip_cert (n := 30565356514031633) (x := 213957495598144540) (t := 1) state_248 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_570553321595077739 Factorization.one)) (by decide)

theorem state_250 : Certified 30565356514031635 213957495598144536 :=
  jump_cert (n := 30565356514031634) (x := 213957495598144539) state_249 (by decide) (by decide) (by decide)

theorem prime_1381 : Nat.Prime 1381 := by norm_num

theorem prime_8287 : Nat.Prime 8287 := by
  apply lucas_primality 8287 (3 : ZMod 8287)
  · change (3 : ZMod 8287)^8286 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8287-1) [2, 3, 1381] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1381 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1381 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 8287)^4143 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8287)^2762 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8287)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_3977761 : Nat.Prime 3977761 := by
  apply lucas_primality 3977761 (11 : ZMod 3977761)
  · change (11 : ZMod 3977761)^3977760 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3977761-1) [2, 2, 2, 2, 2, 3, 5, 8287] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_8287 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 8287 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 3977761)^1988880 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 3977761)^1325920 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 3977761)^795552 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 3977761)^480 ≠ 1
      reduce_mod_char; decide


theorem prime_1039 : Nat.Prime 1039 := by norm_num

theorem prime_1546033 : Nat.Prime 1546033 := by
  apply lucas_primality 1546033 (5 : ZMod 1546033)
  · change (5 : ZMod 1546033)^1546032 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1546033-1) [2, 2, 2, 2, 3, 31, 1039] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_1039 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 1039 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 1546033)^773016 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1546033)^515344 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1546033)^49872 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1546033)^1488 ≠ 1
      reduce_mod_char; decide


theorem prime_15460331 : Nat.Prime 15460331 := by
  apply lucas_primality 15460331 (2 : ZMod 15460331)
  · change (2 : ZMod 15460331)^15460330 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15460331-1) [2, 5, 1546033] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_1546033 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 1546033 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 15460331)^7730165 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15460331)^3092066 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15460331)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_2141 : Nat.Prime 2141 := by norm_num

theorem state_251 : Certified 30565356514031639 213957495598144532 :=
  skip_cert (n := 30565356514031635) (x := 213957495598144536) (t := 4) state_250 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_2141 (Factorization.mul prime_3977761 (Factorization.mul prime_15460331 Factorization.one)))) (by decide)

theorem state_252 : Certified 30565356514031640 213957495598144519 :=
  jump_cert (n := 30565356514031639) (x := 213957495598144532) state_251 (by decide) (by decide) (by decide)

theorem prime_2341 : Nat.Prime 2341 := by norm_num

theorem prime_4801 : Nat.Prime 4801 := by norm_num

theorem prime_539478769 : Nat.Prime 539478769 := by
  apply lucas_primality 539478769 (13 : ZMod 539478769)
  · change (13 : ZMod 539478769)^539478768 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (539478769-1) [2, 2, 2, 2, 3, 2341, 4801] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2341 (Factorization.mul prime_4801 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2341 ∨ q = 4801 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (13 : ZMod 539478769)^269739384 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 539478769)^179826256 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 539478769)^230448 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 539478769)^112368 ≠ 1
      reduce_mod_char; decide


theorem prime_15105405533 : Nat.Prime 15105405533 := by
  apply lucas_primality 15105405533 (2 : ZMod 15105405533)
  · change (2 : ZMod 15105405533)^15105405532 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15105405533-1) [2, 2, 7, 539478769] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_539478769 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 539478769 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 15105405533)^7552702766 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15105405533)^2157915076 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15105405533)^28 ≠ 1
      reduce_mod_char; decide


theorem prime_30210811067 : Nat.Prime 30210811067 := by
  apply lucas_primality 30210811067 (2 : ZMod 30210811067)
  · change (2 : ZMod 30210811067)^30210811066 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (30210811067-1) [2, 15105405533] := (Factorization.mul prime_2 (Factorization.mul prime_15105405533 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 15105405533 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 30210811067)^15105405533 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 30210811067)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_2380611912079601 : Nat.Prime 2380611912079601 := by
  apply lucas_primality 2380611912079601 (3 : ZMod 2380611912079601)
  · change (3 : ZMod 2380611912079601)^2380611912079600 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2380611912079601-1) [2, 2, 2, 2, 5, 5, 197, 30210811067] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_197 (Factorization.mul prime_30210811067 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 197 ∨ q = 30210811067 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 2380611912079601)^1190305956039800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2380611912079601)^476122382415920 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2380611912079601)^12084324426800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2380611912079601)^78800 ≠ 1
      reduce_mod_char; decide


theorem state_253 : Certified 30565356514032175 213957495598143984 :=
  skip_cert (n := 30565356514031640) (x := 213957495598144519) (t := 535) state_252 (by decide) (by decide) (Factorization.mul prime_719 (Factorization.mul prime_2380611912079601 Factorization.one)) (by decide)

theorem state_254 : Certified 30565356514032176 213957495598143265 :=
  jump_cert (n := 30565356514032175) (x := 213957495598143984) state_253 (by decide) (by decide) (by decide)

theorem prime_1820737 : Nat.Prime 1820737 := by
  apply lucas_primality 1820737 (5 : ZMod 1820737)
  · change (5 : ZMod 1820737)^1820736 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1820737-1) [2, 2, 2, 2, 2, 2, 3, 3, 29, 109] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_29 (Factorization.mul prime_109 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 1820737)^910368 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1820737)^606912 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1820737)^62784 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1820737)^16704 ≠ 1
      reduce_mod_char; decide


theorem prime_523 : Nat.Prime 523 := by norm_num

theorem prime_12553 : Nat.Prime 12553 := by
  apply lucas_primality 12553 (5 : ZMod 12553)
  · change (5 : ZMod 12553)^12552 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12553-1) [2, 2, 2, 3, 523] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_523 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 523 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 12553)^6276 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 12553)^4184 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 12553)^24 ≠ 1
      reduce_mod_char; decide


theorem prime_4889 : Nat.Prime 4889 := by norm_num

theorem prime_674683 : Nat.Prime 674683 := by
  apply lucas_primality 674683 (5 : ZMod 674683)
  · change (5 : ZMod 674683)^674682 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (674683-1) [2, 3, 23, 4889] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_4889 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 4889 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 674683)^337341 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 674683)^224894 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 674683)^29334 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 674683)^138 ≠ 1
      reduce_mod_char; decide


theorem state_255 : Certified 30565356514032177 213957495598143264 :=
  skip_cert (n := 30565356514032176) (x := 213957495598143265) (t := 1) state_254 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_37 (Factorization.mul prime_12553 (Factorization.mul prime_674683 (Factorization.mul prime_1820737 Factorization.one))))) (by decide)

theorem state_256 : Certified 30565356514032178 213957495598143261 :=
  jump_cert (n := 30565356514032177) (x := 213957495598143264) state_255 (by decide) (by decide) (by decide)

theorem prime_337 : Nat.Prime 337 := by norm_num

theorem prime_809 : Nat.Prime 809 := by norm_num

theorem prime_4930279 : Nat.Prime 4930279 := by
  apply lucas_primality 4930279 (3 : ZMod 4930279)
  · change (3 : ZMod 4930279)^4930278 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4930279-1) [2, 3, 367, 2239] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_367 (Factorization.mul prime_2239 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 367 ∨ q = 2239 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 4930279)^2465139 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4930279)^1643426 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4930279)^13434 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4930279)^2202 ≠ 1
      reduce_mod_char; decide


theorem prime_7977191423 : Nat.Prime 7977191423 := by
  apply lucas_primality 7977191423 (5 : ZMod 7977191423)
  · change (5 : ZMod 7977191423)^7977191422 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7977191423-1) [2, 809, 4930279] := (Factorization.mul prime_2 (Factorization.mul prime_809 (Factorization.mul prime_4930279 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 809 ∨ q = 4930279 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 7977191423)^3988595711 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7977191423)^9860558 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7977191423)^1618 ≠ 1
      reduce_mod_char; decide


theorem prime_25144107365297 : Nat.Prime 25144107365297 := by
  apply lucas_primality 25144107365297 (3 : ZMod 25144107365297)
  · change (3 : ZMod 25144107365297)^25144107365296 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (25144107365297-1) [2, 2, 2, 2, 197, 7977191423] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_197 (Factorization.mul prime_7977191423 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 197 ∨ q = 7977191423 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 25144107365297)^12572053682648 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 25144107365297)^127635062768 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 25144107365297)^3152 ≠ 1
      reduce_mod_char; decide


theorem prime_16947128364210179 : Nat.Prime 16947128364210179 := by
  apply lucas_primality 16947128364210179 (2 : ZMod 16947128364210179)
  · change (2 : ZMod 16947128364210179)^16947128364210178 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16947128364210179-1) [2, 337, 25144107365297] := (Factorization.mul prime_2 (Factorization.mul prime_337 (Factorization.mul prime_25144107365297 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 337 ∨ q = 25144107365297 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 16947128364210179)^8473564182105089 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 16947128364210179)^50288214730594 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 16947128364210179)^674 ≠ 1
      reduce_mod_char; decide


theorem state_257 : Certified 30565356514032269 213957495598143170 :=
  skip_cert (n := 30565356514032178) (x := 213957495598143261) (t := 91) state_256 (by decide) (by decide) (Factorization.mul prime_101 (Factorization.mul prime_16947128364210179 Factorization.one)) (by decide)

theorem state_258 : Certified 30565356514032270 213957495598143069 :=
  jump_cert (n := 30565356514032269) (x := 213957495598143170) state_257 (by decide) (by decide) (by decide)

theorem state_259 : Certified 30565356514032271 213957495598143060 :=
  jump_cert (n := 30565356514032270) (x := 213957495598143069) state_258 (by decide) (by decide) (by decide)

theorem prime_20461297 : Nat.Prime 20461297 := by
  apply lucas_primality 20461297 (5 : ZMod 20461297)
  · change (5 : ZMod 20461297)^20461296 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20461297-1) [2, 2, 2, 2, 3, 37, 41, 281] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_37 (Factorization.mul prime_41 (Factorization.mul prime_281 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 37 ∨ q = 41 ∨ q = 281 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 20461297)^10230648 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 20461297)^6820432 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 20461297)^553008 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 20461297)^499056 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 20461297)^72816 ≠ 1
      reduce_mod_char; decide


theorem prime_18005941361 : Nat.Prime 18005941361 := by
  apply lucas_primality 18005941361 (12 : ZMod 18005941361)
  · change (12 : ZMod 18005941361)^18005941360 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (18005941361-1) [2, 2, 2, 2, 5, 11, 20461297] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_20461297 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 20461297 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (12 : ZMod 18005941361)^9002970680 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 18005941361)^3601188272 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 18005941361)^1636903760 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 18005941361)^880 ≠ 1
      reduce_mod_char; decide


theorem prime_151 : Nat.Prime 151 := by norm_num

theorem prime_31477 : Nat.Prime 31477 := by
  apply lucas_primality 31477 (6 : ZMod 31477)
  · change (6 : ZMod 31477)^31476 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (31477-1) [2, 2, 3, 43, 61] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_43 (Factorization.mul prime_61 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 43 ∨ q = 61 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 31477)^15738 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 31477)^10492 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 31477)^732 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 31477)^516 ≠ 1
      reduce_mod_char; decide


theorem prime_314771 : Nat.Prime 314771 := by
  apply lucas_primality 314771 (2 : ZMod 314771)
  · change (2 : ZMod 314771)^314770 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (314771-1) [2, 5, 31477] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_31477 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 31477 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 314771)^157385 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 314771)^62954 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 314771)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_95060843 : Nat.Prime 95060843 := by
  apply lucas_primality 95060843 (2 : ZMod 95060843)
  · change (2 : ZMod 95060843)^95060842 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (95060843-1) [2, 151, 314771] := (Factorization.mul prime_2 (Factorization.mul prime_151 (Factorization.mul prime_314771 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 151 ∨ q = 314771 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 95060843)^47530421 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 95060843)^629542 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 95060843)^302 ≠ 1
      reduce_mod_char; decide


theorem state_260 : Certified 30565356525904521 213957495586270810 :=
  skip_cert (n := 30565356514032271) (x := 213957495598143060) (t := 11872250) state_259 (by decide) (by decide) (Factorization.mul prime_95060843 (Factorization.mul prime_18005941361 Factorization.one)) (by decide)

theorem state_261 : Certified 30565356525904522 213957495491209967 :=
  jump_cert (n := 30565356525904521) (x := 213957495586270810) state_260 (by decide) (by decide) (by decide)

theorem prime_13299783901 : Nat.Prime 13299783901 := by
  apply lucas_primality 13299783901 (2 : ZMod 13299783901)
  · change (2 : ZMod 13299783901)^13299783900 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13299783901-1) [2, 2, 3, 5, 5, 13, 43, 71, 1117] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_43 (Factorization.mul prime_71 (Factorization.mul prime_1117 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 43 ∨ q = 71 ∨ q = 1117 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 13299783901)^6649891950 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13299783901)^4433261300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13299783901)^2659956780 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13299783901)^1023060300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13299783901)^309297300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13299783901)^187320900 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13299783901)^11906700 ≠ 1
      reduce_mod_char; decide


theorem prime_115321 : Nat.Prime 115321 := by
  apply lucas_primality 115321 (11 : ZMod 115321)
  · change (11 : ZMod 115321)^115320 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (115321-1) [2, 2, 2, 3, 5, 31, 31] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_31 (Factorization.mul prime_31 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 31 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 115321)^57660 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 115321)^38440 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 115321)^23064 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 115321)^3720 ≠ 1
      reduce_mod_char; decide


theorem prime_1383853 : Nat.Prime 1383853 := by
  apply lucas_primality 1383853 (2 : ZMod 1383853)
  · change (2 : ZMod 1383853)^1383852 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1383853-1) [2, 2, 3, 115321] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_115321 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 115321 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 1383853)^691926 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1383853)^461284 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1383853)^12 ≠ 1
      reduce_mod_char; decide


theorem state_262 : Certified 30565356525904524 213957495491209965 :=
  skip_cert (n := 30565356525904522) (x := 213957495491209967) (t := 2) state_261 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_1383853 (Factorization.mul prime_13299783901 Factorization.one)))) (by decide)

theorem state_263 : Certified 30565356525904525 213957495491209962 :=
  jump_cert (n := 30565356525904524) (x := 213957495491209965) state_262 (by decide) (by decide) (by decide)

theorem prime_2731 : Nat.Prime 2731 := by norm_num

theorem prime_715523 : Nat.Prime 715523 := by
  apply lucas_primality 715523 (2 : ZMod 715523)
  · change (2 : ZMod 715523)^715522 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (715523-1) [2, 131, 2731] := (Factorization.mul prime_2 (Factorization.mul prime_131 (Factorization.mul prime_2731 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 131 ∨ q = 2731 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 715523)^357761 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 715523)^5462 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 715523)^262 ≠ 1
      reduce_mod_char; decide


theorem prime_1431047 : Nat.Prime 1431047 := by
  apply lucas_primality 1431047 (5 : ZMod 1431047)
  · change (5 : ZMod 1431047)^1431046 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1431047-1) [2, 715523] := (Factorization.mul prime_2 (Factorization.mul prime_715523 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 715523 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 1431047)^715523 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1431047)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_105897479 : Nat.Prime 105897479 := by
  apply lucas_primality 105897479 (7 : ZMod 105897479)
  · change (7 : ZMod 105897479)^105897478 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (105897479-1) [2, 37, 1431047] := (Factorization.mul prime_2 (Factorization.mul prime_37 (Factorization.mul prime_1431047 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 37 ∨ q = 1431047 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 105897479)^52948739 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 105897479)^2862094 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 105897479)^74 ≠ 1
      reduce_mod_char; decide


theorem prime_593 : Nat.Prime 593 := by norm_num

theorem prime_1487 : Nat.Prime 1487 := by norm_num

theorem prime_115987 : Nat.Prime 115987 := by
  apply lucas_primality 115987 (2 : ZMod 115987)
  · change (2 : ZMod 115987)^115986 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (115987-1) [2, 3, 13, 1487] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_1487 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 1487 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 115987)^57993 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 115987)^38662 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 115987)^8922 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 115987)^78 ≠ 1
      reduce_mod_char; decide


theorem state_264 : Certified 30565356525904527 213957495491209960 :=
  skip_cert (n := 30565356525904525) (x := 213957495491209962) (t := 2) state_263 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_47 (Factorization.mul prime_593 (Factorization.mul prime_115987 (Factorization.mul prime_105897479 Factorization.one))))) (by decide)

theorem state_265 : Certified 30565356525904528 213957495491209955 :=
  jump_cert (n := 30565356525904527) (x := 213957495491209960) state_264 (by decide) (by decide) (by decide)

theorem prime_4253 : Nat.Prime 4253 := by norm_num

theorem prime_35274383 : Nat.Prime 35274383 := by
  apply lucas_primality 35274383 (5 : ZMod 35274383)
  · change (5 : ZMod 35274383)^35274382 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (35274383-1) [2, 11, 13, 29, 4253] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_13 (Factorization.mul prime_29 (Factorization.mul prime_4253 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 13 ∨ q = 29 ∨ q = 4253 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 35274383)^17637191 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 35274383)^3206762 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 35274383)^2713414 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 35274383)^1216358 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 35274383)^8294 ≠ 1
      reduce_mod_char; decide


theorem prime_493841363 : Nat.Prime 493841363 := by
  apply lucas_primality 493841363 (2 : ZMod 493841363)
  · change (2 : ZMod 493841363)^493841362 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (493841363-1) [2, 7, 35274383] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_35274383 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 35274383 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 493841363)^246920681 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 493841363)^70548766 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 493841363)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_5926096357 : Nat.Prime 5926096357 := by
  apply lucas_primality 5926096357 (5 : ZMod 5926096357)
  · change (5 : ZMod 5926096357)^5926096356 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5926096357-1) [2, 2, 3, 493841363] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_493841363 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 493841363 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 5926096357)^2963048178 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5926096357)^1975365452 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5926096357)^12 ≠ 1
      reduce_mod_char; decide


theorem prime_570553321373267129 : Nat.Prime 570553321373267129 := by
  apply lucas_primality 570553321373267129 (3 : ZMod 570553321373267129)
  · change (3 : ZMod 570553321373267129)^570553321373267128 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (570553321373267129-1) [2, 2, 2, 13, 53, 17467, 5926096357] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_53 (Factorization.mul prime_17467 (Factorization.mul prime_5926096357 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 53 ∨ q = 17467 ∨ q = 5926096357 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 570553321373267129)^285276660686633564 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 570553321373267129)^43888717028712856 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 570553321373267129)^10765157007042776 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 570553321373267129)^32664643119784 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 570553321373267129)^96278104 ≠ 1
      reduce_mod_char; decide


theorem state_266 : Certified 30565356525904530 213957495491209953 :=
  skip_cert (n := 30565356525904528) (x := 213957495491209955) (t := 2) state_265 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_570553321373267129 Factorization.one)) (by decide)

theorem state_267 : Certified 30565356525904531 213957495491209950 :=
  jump_cert (n := 30565356525904530) (x := 213957495491209953) state_266 (by decide) (by decide) (by decide)

theorem prime_5437 : Nat.Prime 5437 := by
  apply lucas_primality 5437 (5 : ZMod 5437)
  · change (5 : ZMod 5437)^5436 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5437-1) [2, 2, 3, 3, 151] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_151 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 151 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 5437)^2718 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5437)^1812 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5437)^36 ≠ 1
      reduce_mod_char; decide


theorem prime_89209 : Nat.Prime 89209 := by
  apply lucas_primality 89209 (22 : ZMod 89209)
  · change (22 : ZMod 89209)^89208 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (89209-1) [2, 2, 2, 3, 3, 3, 7, 59] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_59 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (22 : ZMod 89209)^44604 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 89209)^29736 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 89209)^12744 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 89209)^1512 ≠ 1
      reduce_mod_char; decide


theorem prime_359 : Nat.Prime 359 := by norm_num

theorem prime_532757 : Nat.Prime 532757 := by
  apply lucas_primality 532757 (2 : ZMod 532757)
  · change (2 : ZMod 532757)^532756 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (532757-1) [2, 2, 7, 53, 359] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_53 (Factorization.mul prime_359 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 53 ∨ q = 359 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 532757)^266378 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 532757)^76108 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 532757)^10052 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 532757)^1484 ≠ 1
      reduce_mod_char; decide


theorem prime_2067222178888649 : Nat.Prime 2067222178888649 := by
  apply lucas_primality 2067222178888649 (3 : ZMod 2067222178888649)
  · change (3 : ZMod 2067222178888649)^2067222178888648 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2067222178888649-1) [2, 2, 2, 5437, 89209, 532757] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5437 (Factorization.mul prime_89209 (Factorization.mul prime_532757 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5437 ∨ q = 89209 ∨ q = 532757 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 2067222178888649)^1033611089444324 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2067222178888649)^380213753704 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2067222178888649)^23172798472 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2067222178888649)^3880234664 ≠ 1
      reduce_mod_char; decide


theorem prime_1711659964119801373 : Nat.Prime 1711659964119801373 := by
  apply lucas_primality 1711659964119801373 (2 : ZMod 1711659964119801373)
  · change (2 : ZMod 1711659964119801373)^1711659964119801372 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1711659964119801373-1) [2, 2, 3, 3, 23, 2067222178888649] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_2067222178888649 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 2067222178888649 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1711659964119801373)^855829982059900686 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1711659964119801373)^570553321373267124 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1711659964119801373)^74419998439991364 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1711659964119801373)^828 ≠ 1
      reduce_mod_char; decide


theorem state_268 : Certified 244522852017114481 0 :=
  skip_cert (n := 30565356525904531) (x := 213957495491209950) (t := 213957495491209950) state_267 (by decide) (by decide) (Factorization.mul prime_1711659964119801373 Factorization.one) (by decide)

theorem state_269 : Certified 244522852017114482 1711659964119801373 :=
  restart_cert (n := 244522852017114481) state_268 (by decide) (fun _ => prime_1711659964119801373)

theorem prime_2039 : Nat.Prime 2039 := by norm_num

theorem prime_28547 : Nat.Prime 28547 := by
  apply lucas_primality 28547 (2 : ZMod 28547)
  · change (2 : ZMod 28547)^28546 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (28547-1) [2, 7, 2039] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_2039 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 2039 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 28547)^14273 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28547)^4078 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28547)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_9098328559 : Nat.Prime 9098328559 := by
  apply lucas_primality 9098328559 (3 : ZMod 9098328559)
  · change (3 : ZMod 9098328559)^9098328558 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9098328559-1) [2, 3, 11, 11, 439, 28547] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_439 (Factorization.mul prime_28547 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 439 ∨ q = 28547 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 9098328559)^4549164279 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9098328559)^3032776186 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9098328559)^827120778 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9098328559)^20725122 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9098328559)^318714 ≠ 1
      reduce_mod_char; decide


theorem prime_10333 : Nat.Prime 10333 := by
  apply lucas_primality 10333 (5 : ZMod 10333)
  · change (5 : ZMod 10333)^10332 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10333-1) [2, 2, 3, 3, 7, 41] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_41 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 41 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 10333)^5166 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10333)^3444 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10333)^1476 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10333)^252 ≠ 1
      reduce_mod_char; decide


theorem state_270 : Certified 244522852017114483 1711659964119801372 :=
  skip_cert (n := 244522852017114482) (x := 1711659964119801373) (t := 1) state_269 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_47 (Factorization.mul prime_1033 (Factorization.mul prime_10333 (Factorization.mul prime_9098328559 Factorization.one))))) (by decide)

theorem state_271 : Certified 244522852017114484 1711659964119801369 :=
  jump_cert (n := 244522852017114483) (x := 1711659964119801372) state_270 (by decide) (by decide) (by decide)

theorem prime_37447 : Nat.Prime 37447 := by
  apply lucas_primality 37447 (3 : ZMod 37447)
  · change (3 : ZMod 37447)^37446 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (37447-1) [2, 3, 79, 79] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_79 (Factorization.mul prime_79 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 79 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 37447)^18723 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 37447)^12482 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 37447)^474 ≠ 1
      reduce_mod_char; decide


theorem prime_23041 : Nat.Prime 23041 := by
  apply lucas_primality 23041 (11 : ZMod 23041)
  · change (11 : ZMod 23041)^23040 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (23041-1) [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 Factorization.one))))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (11 : ZMod 23041)^11520 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 23041)^7680 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 23041)^4608 ≠ 1
      reduce_mod_char; decide


theorem prime_45206443 : Nat.Prime 45206443 := by
  apply lucas_primality 45206443 (2 : ZMod 45206443)
  · change (2 : ZMod 45206443)^45206442 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (45206443-1) [2, 3, 3, 109, 23041] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_109 (Factorization.mul prime_23041 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 109 ∨ q = 23041 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 45206443)^22603221 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45206443)^15068814 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45206443)^414738 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45206443)^1962 ≠ 1
      reduce_mod_char; decide


theorem prime_271238659 : Nat.Prime 271238659 := by
  apply lucas_primality 271238659 (2 : ZMod 271238659)
  · change (2 : ZMod 271238659)^271238658 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (271238659-1) [2, 3, 45206443] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_45206443 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 45206443 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 271238659)^135619329 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 271238659)^90412886 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 271238659)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_3152335694899 : Nat.Prime 3152335694899 := by
  apply lucas_primality 3152335694899 (3 : ZMod 3152335694899)
  · change (3 : ZMod 3152335694899)^3152335694898 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3152335694899-1) [2, 3, 13, 149, 271238659] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_149 (Factorization.mul prime_271238659 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 149 ∨ q = 271238659 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 3152335694899)^1576167847449 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152335694899)^1050778564966 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152335694899)^242487361146 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152335694899)^21156615402 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3152335694899)^11622 ≠ 1
      reduce_mod_char; decide


theorem prime_472182059067531413 : Nat.Prime 472182059067531413 := by
  apply lucas_primality 472182059067531413 (2 : ZMod 472182059067531413)
  · change (2 : ZMod 472182059067531413)^472182059067531412 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (472182059067531413-1) [2, 2, 37447, 3152335694899] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_37447 (Factorization.mul prime_3152335694899 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 37447 ∨ q = 3152335694899 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 472182059067531413)^236091029533765706 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 472182059067531413)^12609342779596 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 472182059067531413)^149788 ≠ 1
      reduce_mod_char; decide


theorem state_272 : Certified 244522852017114499 1711659964119801354 :=
  skip_cert (n := 244522852017114484) (x := 1711659964119801369) (t := 15) state_271 (by decide) (by decide) (Factorization.mul prime_29 (Factorization.mul prime_472182059067531413 Factorization.one)) (by decide)

theorem state_273 : Certified 244522852017114500 1711659964119801325 :=
  jump_cert (n := 244522852017114499) (x := 1711659964119801354) state_272 (by decide) (by decide) (by decide)

theorem prime_2729 : Nat.Prime 2729 := by norm_num

theorem prime_191 : Nat.Prime 191 := by norm_num

theorem prime_6113 : Nat.Prime 6113 := by
  apply lucas_primality 6113 (3 : ZMod 6113)
  · change (3 : ZMod 6113)^6112 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6113-1) [2, 2, 2, 2, 2, 191] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_191 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 191 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 6113)^3056 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6113)^32 ≠ 1
      reduce_mod_char; decide


theorem prime_855821 : Nat.Prime 855821 := by
  apply lucas_primality 855821 (2 : ZMod 855821)
  · change (2 : ZMod 855821)^855820 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (855821-1) [2, 2, 5, 7, 6113] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_6113 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 6113 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 855821)^427910 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 855821)^171164 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 855821)^122260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 855821)^140 ≠ 1
      reduce_mod_char; decide


theorem prime_14919400831493 : Nat.Prime 14919400831493 := by
  apply lucas_primality 14919400831493 (2 : ZMod 14919400831493)
  · change (2 : ZMod 14919400831493)^14919400831492 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14919400831493-1) [2, 2, 1597, 2729, 855821] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1597 (Factorization.mul prime_2729 (Factorization.mul prime_855821 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1597 ∨ q = 2729 ∨ q = 855821 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 14919400831493)^7459700415746 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14919400831493)^9342142036 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14919400831493)^5466984548 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14919400831493)^17432852 ≠ 1
      reduce_mod_char; decide


theorem state_274 : Certified 244522852017114501 1711659964119801324 :=
  skip_cert (n := 244522852017114500) (x := 1711659964119801325) (t := 1) state_273 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_71 (Factorization.mul prime_139 (Factorization.mul prime_14919400831493 Factorization.one))))) (by decide)

theorem state_275 : Certified 244522852017114502 1711659964119801321 :=
  jump_cert (n := 244522852017114501) (x := 1711659964119801324) state_274 (by decide) (by decide) (by decide)

theorem prime_3301 : Nat.Prime 3301 := by norm_num

theorem prime_4093 : Nat.Prime 4093 := by norm_num

theorem prime_19751 : Nat.Prime 19751 := by
  apply lucas_primality 19751 (7 : ZMod 19751)
  · change (7 : ZMod 19751)^19750 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19751-1) [2, 5, 5, 5, 79] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_79 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 79 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 19751)^9875 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 19751)^3950 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 19751)^250 ≠ 1
      reduce_mod_char; decide


theorem prime_39503 : Nat.Prime 39503 := by
  apply lucas_primality 39503 (5 : ZMod 39503)
  · change (5 : ZMod 39503)^39502 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (39503-1) [2, 19751] := (Factorization.mul prime_2 (Factorization.mul prime_19751 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19751 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 39503)^19751 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 39503)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_58709723212691 : Nat.Prime 58709723212691 := by
  apply lucas_primality 58709723212691 (6 : ZMod 58709723212691)
  · change (6 : ZMod 58709723212691)^58709723212690 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (58709723212691-1) [2, 5, 11, 3301, 4093, 39503] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_3301 (Factorization.mul prime_4093 (Factorization.mul prime_39503 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 3301 ∨ q = 4093 ∨ q = 39503 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 58709723212691)^29354861606345 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 58709723212691)^11741944642538 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 58709723212691)^5337247564790 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 58709723212691)^17785435690 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 58709723212691)^14343934330 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 58709723212691)^1486209230 ≠ 1
      reduce_mod_char; decide


theorem prime_1303 : Nat.Prime 1303 := by norm_num

theorem state_276 : Certified 244522852017114589 1711659964119801234 :=
  skip_cert (n := 244522852017114502) (x := 1711659964119801321) (t := 87) state_275 (by decide) (by decide) (Factorization.mul prime_179 (Factorization.mul prime_1303 (Factorization.mul prime_58709723212691 Factorization.one))) (by decide)

theorem state_277 : Certified 244522852017114590 1711659964119801055 :=
  jump_cert (n := 244522852017114589) (x := 1711659964119801234) state_276 (by decide) (by decide) (by decide)

theorem prime_17317 : Nat.Prime 17317 := by
  apply lucas_primality 17317 (2 : ZMod 17317)
  · change (2 : ZMod 17317)^17316 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (17317-1) [2, 2, 3, 3, 13, 37] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_37 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 37 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 17317)^8658 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17317)^5772 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17317)^1332 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 17317)^468 ≠ 1
      reduce_mod_char; decide


theorem prime_619 : Nat.Prime 619 := by norm_num

theorem prime_21559259 : Nat.Prime 21559259 := by
  apply lucas_primality 21559259 (2 : ZMod 21559259)
  · change (2 : ZMod 21559259)^21559258 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21559259-1) [2, 7, 79, 101, 193] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_79 (Factorization.mul prime_101 (Factorization.mul prime_193 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 79 ∨ q = 101 ∨ q = 193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 21559259)^10779629 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21559259)^3079894 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21559259)^272902 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21559259)^213458 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21559259)^111706 ≠ 1
      reduce_mod_char; decide


theorem state_278 : Certified 244522852017114591 1711659964119801054 :=
  skip_cert (n := 244522852017114590) (x := 1711659964119801055) (t := 1) state_277 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_619 (Factorization.mul prime_17317 (Factorization.mul prime_19751 (Factorization.mul prime_21559259 Factorization.one))))) (by decide)

theorem state_279 : Certified 244522852017114592 1711659964119801051 :=
  jump_cert (n := 244522852017114591) (x := 1711659964119801054) state_278 (by decide) (by decide) (by decide)

theorem prime_1627 : Nat.Prime 1627 := by norm_num

theorem prime_21193 : Nat.Prime 21193 := by
  apply lucas_primality 21193 (11 : ZMod 21193)
  · change (11 : ZMod 21193)^21192 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21193-1) [2, 2, 2, 3, 883] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_883 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 883 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (11 : ZMod 21193)^10596 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 21193)^7064 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 21193)^24 ≠ 1
      reduce_mod_char; decide


theorem prime_696491 : Nat.Prime 696491 := by
  apply lucas_primality 696491 (2 : ZMod 696491)
  · change (2 : ZMod 696491)^696490 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (696491-1) [2, 5, 17, 17, 241] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_17 (Factorization.mul prime_17 (Factorization.mul prime_241 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 17 ∨ q = 241 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 696491)^348245 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696491)^139298 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696491)^40970 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 696491)^2890 ≠ 1
      reduce_mod_char; decide


theorem prime_1873225678927279 : Nat.Prime 1873225678927279 := by
  apply lucas_primality 1873225678927279 (3 : ZMod 1873225678927279)
  · change (3 : ZMod 1873225678927279)^1873225678927278 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1873225678927279-1) [2, 3, 13, 1627, 21193, 696491] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_1627 (Factorization.mul prime_21193 (Factorization.mul prime_696491 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 1627 ∨ q = 21193 ∨ q = 696491 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1873225678927279)^936612839463639 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1873225678927279)^624408559642426 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1873225678927279)^144094282994406 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1873225678927279)^1151337233514 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1873225678927279)^88388886846 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1873225678927279)^2689518858 ≠ 1
      reduce_mod_char; decide


theorem prime_805487041938729971 : Nat.Prime 805487041938729971 := by
  apply lucas_primality 805487041938729971 (2 : ZMod 805487041938729971)
  · change (2 : ZMod 805487041938729971)^805487041938729970 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (805487041938729971-1) [2, 5, 43, 1873225678927279] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_43 (Factorization.mul prime_1873225678927279 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 43 ∨ q = 1873225678927279 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 805487041938729971)^402743520969364985 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 805487041938729971)^161097408387745994 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 805487041938729971)^18732256789272790 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 805487041938729971)^430 ≠ 1
      reduce_mod_char; decide


theorem state_280 : Certified 244522852017114597 1711659964119801046 :=
  skip_cert (n := 244522852017114592) (x := 1711659964119801051) (t := 5) state_279 (by decide) (by decide) (Factorization.mul prime_17 (Factorization.mul prime_805487041938729971 Factorization.one)) (by decide)

theorem state_281 : Certified 244522852017114598 1711659964119801029 :=
  jump_cert (n := 244522852017114597) (x := 1711659964119801046) state_280 (by decide) (by decide) (by decide)

theorem prime_3491 : Nat.Prime 3491 := by norm_num

theorem prime_783023 : Nat.Prime 783023 := by
  apply lucas_primality 783023 (5 : ZMod 783023)
  · change (5 : ZMod 783023)^783022 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (783023-1) [2, 53, 83, 89] := (Factorization.mul prime_2 (Factorization.mul prime_53 (Factorization.mul prime_83 (Factorization.mul prime_89 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 53 ∨ q = 83 ∨ q = 89 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 783023)^391511 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 783023)^14774 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 783023)^9434 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 783023)^8798 ≠ 1
      reduce_mod_char; decide


theorem prime_33757 : Nat.Prime 33757 := by
  apply lucas_primality 33757 (2 : ZMod 33757)
  · change (2 : ZMod 33757)^33756 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (33757-1) [2, 2, 3, 29, 97] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_29 (Factorization.mul prime_97 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 97 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 33757)^16878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 33757)^11252 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 33757)^1164 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 33757)^348 ≠ 1
      reduce_mod_char; decide


theorem state_282 : Certified 244522852017114600 1711659964119801027 :=
  skip_cert (n := 244522852017114598) (x := 1711659964119801029) (t := 2) state_281 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_761 (Factorization.mul prime_3491 (Factorization.mul prime_33757 (Factorization.mul prime_783023 Factorization.one))))))) (by decide)

theorem state_283 : Certified 244522852017114601 1711659964119801024 :=
  jump_cert (n := 244522852017114600) (x := 1711659964119801027) state_282 (by decide) (by decide) (by decide)

theorem prime_10303 : Nat.Prime 10303 := by
  apply lucas_primality 10303 (3 : ZMod 10303)
  · change (3 : ZMod 10303)^10302 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10303-1) [2, 3, 17, 101] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_101 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 101 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 10303)^5151 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10303)^3434 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10303)^606 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10303)^102 ≠ 1
      reduce_mod_char; decide


theorem prime_41213 : Nat.Prime 41213 := by
  apply lucas_primality 41213 (2 : ZMod 41213)
  · change (2 : ZMod 41213)^41212 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (41213-1) [2, 2, 10303] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_10303 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 10303 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 41213)^20606 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 41213)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_1103 : Nat.Prime 1103 := by norm_num

theorem prime_461 : Nat.Prime 461 := by norm_num

theorem prime_955193 : Nat.Prime 955193 := by
  apply lucas_primality 955193 (3 : ZMod 955193)
  · change (3 : ZMod 955193)^955192 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (955193-1) [2, 2, 2, 7, 37, 461] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_37 (Factorization.mul prime_461 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 37 ∨ q = 461 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 955193)^477596 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 955193)^136456 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 955193)^25816 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 955193)^2072 ≠ 1
      reduce_mod_char; decide


theorem prime_379288036441 : Nat.Prime 379288036441 := by
  apply lucas_primality 379288036441 (14 : ZMod 379288036441)
  · change (14 : ZMod 379288036441)^379288036440 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (379288036441-1) [2, 2, 2, 3, 3, 5, 1103, 955193] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_1103 (Factorization.mul prime_955193 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 1103 ∨ q = 955193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 379288036441)^189644018220 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 379288036441)^126429345480 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 379288036441)^75857607288 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 379288036441)^343869480 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 379288036441)^397080 ≠ 1
      reduce_mod_char; decide


theorem prime_187579174150115197 : Nat.Prime 187579174150115197 := by
  apply lucas_primality 187579174150115197 (5 : ZMod 187579174150115197)
  · change (5 : ZMod 187579174150115197)^187579174150115196 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (187579174150115197-1) [2, 2, 3, 41213, 379288036441] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_41213 (Factorization.mul prime_379288036441 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 41213 ∨ q = 379288036441 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 187579174150115197)^93789587075057598 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 187579174150115197)^62526391383371732 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 187579174150115197)^4551456437292 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 187579174150115197)^494556 ≠ 1
      reduce_mod_char; decide


theorem state_284 : Certified 244522852017114644 1711659964119800981 :=
  skip_cert (n := 244522852017114601) (x := 1711659964119801024) (t := 43) state_283 (by decide) (by decide) (Factorization.mul prime_73 (Factorization.mul prime_187579174150115197 Factorization.one)) (by decide)

theorem state_285 : Certified 244522852017114645 1711659964119800908 :=
  jump_cert (n := 244522852017114644) (x := 1711659964119800981) state_284 (by decide) (by decide) (by decide)

theorem prime_1493 : Nat.Prime 1493 := by norm_num

theorem prime_13873 : Nat.Prime 13873 := by
  apply lucas_primality 13873 (5 : ZMod 13873)
  · change (5 : ZMod 13873)^13872 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13873-1) [2, 2, 2, 2, 3, 17, 17] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_17 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 13873)^6936 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13873)^4624 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13873)^816 ≠ 1
      reduce_mod_char; decide


theorem prime_721397 : Nat.Prime 721397 := by
  apply lucas_primality 721397 (2 : ZMod 721397)
  · change (2 : ZMod 721397)^721396 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (721397-1) [2, 2, 13, 13873] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_13873 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 13873 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 721397)^360698 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 721397)^55492 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 721397)^52 ≠ 1
      reduce_mod_char; decide


theorem prime_16129836717697 : Nat.Prime 16129836717697 := by
  apply lucas_primality 16129836717697 (10 : ZMod 16129836717697)
  · change (10 : ZMod 16129836717697)^16129836717696 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16129836717697-1) [2, 2, 2, 2, 2, 2, 2, 3, 3, 13, 1493, 721397] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_1493 (Factorization.mul prime_721397 Factorization.one))))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 1493 ∨ q = 721397 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 16129836717697)^8064918358848 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 16129836717697)^5376612239232 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 16129836717697)^1240756670592 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 16129836717697)^10803641472 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 16129836717697)^22359168 ≠ 1
      reduce_mod_char; decide


theorem prime_14149 : Nat.Prime 14149 := by
  apply lucas_primality 14149 (6 : ZMod 14149)
  · change (6 : ZMod 14149)^14148 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14149-1) [2, 2, 3, 3, 3, 131] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_131 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 131 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 14149)^7074 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 14149)^4716 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 14149)^108 ≠ 1
      reduce_mod_char; decide


theorem prime_848941 : Nat.Prime 848941 := by
  apply lucas_primality 848941 (2 : ZMod 848941)
  · change (2 : ZMod 848941)^848940 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (848941-1) [2, 2, 3, 5, 14149] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_14149 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 14149 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 848941)^424470 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 848941)^282980 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 848941)^169788 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 848941)^60 ≠ 1
      reduce_mod_char; decide


theorem state_286 : Certified 244522852017220561 1711659964119694992 :=
  skip_cert (n := 244522852017114645) (x := 1711659964119800908) (t := 105916) state_285 (by decide) (by decide) (Factorization.mul prime_848941 (Factorization.mul prime_16129836717697 Factorization.one)) (by decide)

theorem state_287 : Certified 244522852017220562 1711659964118846051 :=
  jump_cert (n := 244522852017220561) (x := 1711659964119694992) state_286 (by decide) (by decide) (by decide)

theorem prime_4831 : Nat.Prime 4831 := by norm_num

theorem prime_144931 : Nat.Prime 144931 := by
  apply lucas_primality 144931 (10 : ZMod 144931)
  · change (10 : ZMod 144931)^144930 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (144931-1) [2, 3, 5, 4831] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_4831 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 4831 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 144931)^72465 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 144931)^48310 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 144931)^28986 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 144931)^30 ≠ 1
      reduce_mod_char; decide


theorem prime_2137279 : Nat.Prime 2137279 := by
  apply lucas_primality 2137279 (3 : ZMod 2137279)
  · change (3 : ZMod 2137279)^2137278 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2137279-1) [2, 3, 11, 13, 47, 53] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_13 (Factorization.mul prime_47 (Factorization.mul prime_53 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 13 ∨ q = 47 ∨ q = 53 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 2137279)^1068639 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2137279)^712426 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2137279)^194298 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2137279)^164406 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2137279)^45474 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2137279)^40326 ≠ 1
      reduce_mod_char; decide


theorem prime_17965962999443 : Nat.Prime 17965962999443 := by
  apply lucas_primality 17965962999443 (5 : ZMod 17965962999443)
  · change (5 : ZMod 17965962999443)^17965962999442 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (17965962999443-1) [2, 29, 144931, 2137279] := (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_144931 (Factorization.mul prime_2137279 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 144931 ∨ q = 2137279 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 17965962999443)^8982981499721 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 17965962999443)^619515965498 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 17965962999443)^123962182 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 17965962999443)^8405998 ≠ 1
      reduce_mod_char; decide


theorem state_288 : Certified 244522852017220564 1711659964118846049 :=
  skip_cert (n := 244522852017220562) (x := 1711659964118846051) (t := 2) state_287 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_6299 (Factorization.mul prime_17965962999443 Factorization.one)))) (by decide)

theorem state_289 : Certified 244522852017220565 1711659964118846038 :=
  jump_cert (n := 244522852017220564) (x := 1711659964118846049) state_288 (by decide) (by decide) (by decide)

theorem prime_317 : Nat.Prime 317 := by norm_num

theorem prime_776651 : Nat.Prime 776651 := by
  apply lucas_primality 776651 (2 : ZMod 776651)
  · change (2 : ZMod 776651)^776650 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (776651-1) [2, 5, 5, 7, 7, 317] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_317 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 317 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 776651)^388325 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 776651)^155330 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 776651)^110950 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 776651)^2450 ≠ 1
      reduce_mod_char; decide


theorem prime_8792843423387 : Nat.Prime 8792843423387 := by
  apply lucas_primality 8792843423387 (2 : ZMod 8792843423387)
  · change (2 : ZMod 8792843423387)^8792843423386 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8792843423387-1) [2, 11, 11, 11, 4253, 776651] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_4253 (Factorization.mul prime_776651 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 4253 ∨ q = 776651 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 8792843423387)^4396421711693 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8792843423387)^799349402126 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8792843423387)^2067444962 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8792843423387)^11321486 ≠ 1
      reduce_mod_char; decide


theorem prime_331 : Nat.Prime 331 := by norm_num

theorem prime_5297 : Nat.Prime 5297 := by
  apply lucas_primality 5297 (3 : ZMod 5297)
  · change (3 : ZMod 5297)^5296 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5297-1) [2, 2, 2, 2, 331] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_331 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 331 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 5297)^2648 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5297)^16 ≠ 1
      reduce_mod_char; decide


theorem prime_519107 : Nat.Prime 519107 := by
  apply lucas_primality 519107 (2 : ZMod 519107)
  · change (2 : ZMod 519107)^519106 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (519107-1) [2, 7, 7, 5297] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_5297 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 5297 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 519107)^259553 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 519107)^74158 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 519107)^98 ≠ 1
      reduce_mod_char; decide


theorem state_290 : Certified 244522852017220566 1711659964118846037 :=
  skip_cert (n := 244522852017220565) (x := 1711659964118846038) (t := 1) state_289 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_519107 (Factorization.mul prime_8792843423387 Factorization.one))) (by decide)

theorem state_291 : Certified 244522852017220567 1711659964118846034 :=
  jump_cert (n := 244522852017220566) (x := 1711659964118846037) state_290 (by decide) (by decide) (by decide)

theorem prime_263 : Nat.Prime 263 := by norm_num

theorem prime_185153 : Nat.Prime 185153 := by
  apply lucas_primality 185153 (3 : ZMod 185153)
  · change (3 : ZMod 185153)^185152 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (185153-1) [2, 2, 2, 2, 2, 2, 11, 263] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_263 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 263 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 185153)^92576 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 185153)^16832 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 185153)^704 ≠ 1
      reduce_mod_char; decide


theorem prime_1931 : Nat.Prime 1931 := by norm_num

theorem prime_115861 : Nat.Prime 115861 := by
  apply lucas_primality 115861 (2 : ZMod 115861)
  · change (2 : ZMod 115861)^115860 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (115861-1) [2, 2, 3, 5, 1931] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_1931 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 1931 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 115861)^57930 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 115861)^38620 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 115861)^23172 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 115861)^60 ≠ 1
      reduce_mod_char; decide


theorem prime_2214798877 : Nat.Prime 2214798877 := by
  apply lucas_primality 2214798877 (5 : ZMod 2214798877)
  · change (5 : ZMod 2214798877)^2214798876 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2214798877-1) [2, 2, 3, 3, 3, 3, 59, 115861] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_59 (Factorization.mul prime_115861 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 59 ∨ q = 115861 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 2214798877)^1107399438 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2214798877)^738266292 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2214798877)^37538964 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2214798877)^19116 ≠ 1
      reduce_mod_char; decide


theorem prime_3280613251785449 : Nat.Prime 3280613251785449 := by
  apply lucas_primality 3280613251785449 (3 : ZMod 3280613251785449)
  · change (3 : ZMod 3280613251785449)^3280613251785448 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3280613251785449-1) [2, 2, 2, 185153, 2214798877] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_185153 (Factorization.mul prime_2214798877 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 185153 ∨ q = 2214798877 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 3280613251785449)^1640306625892724 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3280613251785449)^17718391016 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3280613251785449)^1481224 ≠ 1
      reduce_mod_char; decide


theorem prime_6561226503570899 : Nat.Prime 6561226503570899 := by
  apply lucas_primality 6561226503570899 (2 : ZMod 6561226503570899)
  · change (2 : ZMod 6561226503570899)^6561226503570898 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6561226503570899-1) [2, 3280613251785449] := (Factorization.mul prime_2 (Factorization.mul prime_3280613251785449 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3280613251785449 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 6561226503570899)^3280613251785449 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6561226503570899)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_2087 : Nat.Prime 2087 := by norm_num

theorem state_292 : Certified 244522852017221981 1711659964118844620 :=
  skip_cert (n := 244522852017220567) (x := 1711659964118846034) (t := 1414) state_291 (by decide) (by decide) (Factorization.mul prime_2087 (Factorization.mul prime_6561226503570899 Factorization.one)) (by decide)

theorem state_293 : Certified 244522852017221982 1711659964118842533 :=
  jump_cert (n := 244522852017221981) (x := 1711659964118844620) state_292 (by decide) (by decide) (by decide)

theorem state_294 : Certified 244522852017221983 1711659964118842530 :=
  jump_cert (n := 244522852017221982) (x := 1711659964118842533) state_293 (by decide) (by decide) (by decide)

theorem prime_197621 : Nat.Prime 197621 := by
  apply lucas_primality 197621 (2 : ZMod 197621)
  · change (2 : ZMod 197621)^197620 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (197621-1) [2, 2, 5, 41, 241] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_41 (Factorization.mul prime_241 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 41 ∨ q = 241 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 197621)^98810 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 197621)^39524 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 197621)^4820 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 197621)^820 ≠ 1
      reduce_mod_char; decide


theorem prime_395243 : Nat.Prime 395243 := by
  apply lucas_primality 395243 (2 : ZMod 395243)
  · change (2 : ZMod 395243)^395242 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (395243-1) [2, 197621] := (Factorization.mul prime_2 (Factorization.mul prime_197621 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 197621 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 395243)^197621 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 395243)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_4451 : Nat.Prime 4451 := by norm_num

theorem prime_2225501 : Nat.Prime 2225501 := by
  apply lucas_primality 2225501 (2 : ZMod 2225501)
  · change (2 : ZMod 2225501)^2225500 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2225501-1) [2, 2, 5, 5, 5, 4451] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_4451 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 4451 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 2225501)^1112750 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2225501)^445100 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2225501)^500 ≠ 1
      reduce_mod_char; decide


theorem prime_35461 : Nat.Prime 35461 := by
  apply lucas_primality 35461 (6 : ZMod 35461)
  · change (6 : ZMod 35461)^35460 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (35461-1) [2, 2, 3, 3, 5, 197] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_197 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 197 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 35461)^17730 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 35461)^11820 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 35461)^7092 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 35461)^180 ≠ 1
      reduce_mod_char; decide


theorem state_295 : Certified 244522852017222021 1711659964118842492 :=
  skip_cert (n := 244522852017221983) (x := 1711659964118842530) (t := 38) state_294 (by decide) (by decide) (Factorization.mul prime_439 (Factorization.mul prime_35461 (Factorization.mul prime_395243 (Factorization.mul prime_2225501 Factorization.one)))) (by decide)

theorem state_296 : Certified 244522852017222022 1711659964118842053 :=
  jump_cert (n := 244522852017222021) (x := 1711659964118842492) state_295 (by decide) (by decide) (by decide)

theorem prime_1423 : Nat.Prime 1423 := by norm_num

theorem prime_3433 : Nat.Prime 3433 := by norm_num

theorem prime_82393 : Nat.Prime 82393 := by
  apply lucas_primality 82393 (5 : ZMod 82393)
  · change (5 : ZMod 82393)^82392 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (82393-1) [2, 2, 2, 3, 3433] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3433 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 3433 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 82393)^41196 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 82393)^27464 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 82393)^24 ≠ 1
      reduce_mod_char; decide


theorem prime_157577601217 : Nat.Prime 157577601217 := by
  apply lucas_primality 157577601217 (5 : ZMod 157577601217)
  · change (5 : ZMod 157577601217)^157577601216 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (157577601217-1) [2, 2, 2, 2, 2, 2, 3, 7, 1423, 82393] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_1423 (Factorization.mul prime_82393 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 1423 ∨ q = 82393 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 157577601217)^78788800608 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 157577601217)^52525867072 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 157577601217)^22511085888 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 157577601217)^110736192 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 157577601217)^1912512 ≠ 1
      reduce_mod_char; decide


theorem prime_1231 : Nat.Prime 1231 := by norm_num

theorem prime_36931 : Nat.Prime 36931 := by
  apply lucas_primality 36931 (2 : ZMod 36931)
  · change (2 : ZMod 36931)^36930 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (36931-1) [2, 3, 5, 1231] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_1231 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 1231 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 36931)^18465 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36931)^12310 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36931)^7386 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36931)^30 ≠ 1
      reduce_mod_char; decide


theorem state_297 : Certified 244522852017222026 1711659964118842049 :=
  skip_cert (n := 244522852017222022) (x := 1711659964118842053) (t := 4) state_296 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_181 (Factorization.mul prime_36931 (Factorization.mul prime_157577601217 Factorization.one)))) (by decide)

theorem state_298 : Certified 244522852017222027 1711659964118842036 :=
  jump_cert (n := 244522852017222026) (x := 1711659964118842049) state_297 (by decide) (by decide) (by decide)

theorem prime_3259 : Nat.Prime 3259 := by norm_num

theorem prime_71699 : Nat.Prime 71699 := by
  apply lucas_primality 71699 (2 : ZMod 71699)
  · change (2 : ZMod 71699)^71698 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (71699-1) [2, 11, 3259] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_3259 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 3259 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 71699)^35849 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 71699)^6518 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 71699)^22 ≠ 1
      reduce_mod_char; decide


theorem prime_853 : Nat.Prime 853 := by norm_num

theorem prime_491329 : Nat.Prime 491329 := by
  apply lucas_primality 491329 (13 : ZMod 491329)
  · change (13 : ZMod 491329)^491328 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (491329-1) [2, 2, 2, 2, 2, 2, 3, 3, 853] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_853 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 853 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (13 : ZMod 491329)^245664 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 491329)^163776 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 491329)^576 ≠ 1
      reduce_mod_char; decide


theorem prime_559132403 : Nat.Prime 559132403 := by
  apply lucas_primality 559132403 (2 : ZMod 559132403)
  · change (2 : ZMod 559132403)^559132402 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (559132403-1) [2, 569, 491329] := (Factorization.mul prime_2 (Factorization.mul prime_569 (Factorization.mul prime_491329 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 569 ∨ q = 491329 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 559132403)^279566201 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 559132403)^982658 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 559132403)^1138 ≠ 1
      reduce_mod_char; decide


theorem prime_400892341626971 : Nat.Prime 400892341626971 := by
  apply lucas_primality 400892341626971 (2 : ZMod 400892341626971)
  · change (2 : ZMod 400892341626971)^400892341626970 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (400892341626971-1) [2, 5, 71699, 559132403] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_71699 (Factorization.mul prime_559132403 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 71699 ∨ q = 559132403 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 400892341626971)^200446170813485 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 400892341626971)^80178468325394 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 400892341626971)^5591324030 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 400892341626971)^716990 ≠ 1
      reduce_mod_char; decide


theorem prime_8539 : Nat.Prime 8539 := by
  apply lucas_primality 8539 (2 : ZMod 8539)
  · change (2 : ZMod 8539)^8538 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8539-1) [2, 3, 1423] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1423 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1423 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 8539)^4269 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8539)^2846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8539)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_34157 : Nat.Prime 34157 := by
  apply lucas_primality 34157 (2 : ZMod 34157)
  · change (2 : ZMod 34157)^34156 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (34157-1) [2, 2, 8539] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_8539 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 8539 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 34157)^17078 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 34157)^4 ≠ 1
      reduce_mod_char; decide


theorem state_299 : Certified 244522852017225758 1711659964118838305 :=
  skip_cert (n := 244522852017222027) (x := 1711659964118842036) (t := 3731) state_298 (by decide) (by decide) (Factorization.mul prime_34157 (Factorization.mul prime_400892341626971 Factorization.one)) (by decide)

theorem state_300 : Certified 244522852017225759 1711659964118804148 :=
  jump_cert (n := 244522852017225758) (x := 1711659964118838305) state_299 (by decide) (by decide) (by decide)

theorem state_301 : Certified 244522852017225760 1711659964118804145 :=
  jump_cert (n := 244522852017225759) (x := 1711659964118804148) state_300 (by decide) (by decide) (by decide)

theorem prime_1307 : Nat.Prime 1307 := by norm_num

theorem prime_2693 : Nat.Prime 2693 := by norm_num

theorem prime_2081 : Nat.Prime 2081 := by norm_num

theorem prime_266369 : Nat.Prime 266369 := by
  apply lucas_primality 266369 (3 : ZMod 266369)
  · change (3 : ZMod 266369)^266368 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (266369-1) [2, 2, 2, 2, 2, 2, 2, 2081] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2081 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2081 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 266369)^133184 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 266369)^128 ≠ 1
      reduce_mod_char; decide


theorem prime_6392857 : Nat.Prime 6392857 := by
  apply lucas_primality 6392857 (5 : ZMod 6392857)
  · change (5 : ZMod 6392857)^6392856 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6392857-1) [2, 2, 2, 3, 266369] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_266369 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 266369 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 6392857)^3196428 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6392857)^2130952 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6392857)^24 ≠ 1
      reduce_mod_char; decide


theorem prime_1755098655851347 : Nat.Prime 1755098655851347 := by
  apply lucas_primality 1755098655851347 (2 : ZMod 1755098655851347)
  · change (2 : ZMod 1755098655851347)^1755098655851346 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1755098655851347-1) [2, 3, 13, 1307, 2693, 6392857] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_1307 (Factorization.mul prime_2693 (Factorization.mul prime_6392857 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 1307 ∨ q = 2693 ∨ q = 6392857 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1755098655851347)^877549327925673 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1755098655851347)^585032885283782 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1755098655851347)^135007588911642 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1755098655851347)^1342845184278 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1755098655851347)^651726199722 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1755098655851347)^274540578 ≠ 1
      reduce_mod_char; decide


theorem prime_291346376871323603 : Nat.Prime 291346376871323603 := by
  apply lucas_primality 291346376871323603 (2 : ZMod 291346376871323603)
  · change (2 : ZMod 291346376871323603)^291346376871323602 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (291346376871323603-1) [2, 83, 1755098655851347] := (Factorization.mul prime_2 (Factorization.mul prime_83 (Factorization.mul prime_1755098655851347 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 83 ∨ q = 1755098655851347 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 291346376871323603)^145673188435661801 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 291346376871323603)^3510197311702694 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 291346376871323603)^166 ≠ 1
      reduce_mod_char; decide


theorem state_302 : Certified 244522852017225783 1711659964118804122 :=
  skip_cert (n := 244522852017225760) (x := 1711659964118804145) (t := 23) state_301 (by decide) (by decide) (Factorization.mul prime_47 (Factorization.mul prime_291346376871323603 Factorization.one)) (by decide)

theorem state_303 : Certified 244522852017225784 1711659964118804075 :=
  jump_cert (n := 244522852017225783) (x := 1711659964118804122) state_302 (by decide) (by decide) (by decide)

theorem prime_3307 : Nat.Prime 3307 := by norm_num

theorem prime_13229 : Nat.Prime 13229 := by
  apply lucas_primality 13229 (2 : ZMod 13229)
  · change (2 : ZMod 13229)^13228 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13229-1) [2, 2, 3307] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3307 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3307 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 13229)^6614 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13229)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_36691 : Nat.Prime 36691 := by
  apply lucas_primality 36691 (2 : ZMod 36691)
  · change (2 : ZMod 36691)^36690 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (36691-1) [2, 3, 5, 1223] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_1223 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 1223 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 36691)^18345 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36691)^12230 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36691)^7338 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36691)^30 ≠ 1
      reduce_mod_char; decide


theorem prime_58411 : Nat.Prime 58411 := by
  apply lucas_primality 58411 (2 : ZMod 58411)
  · change (2 : ZMod 58411)^58410 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (58411-1) [2, 3, 3, 5, 11, 59] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_59 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 58411)^29205 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 58411)^19470 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 58411)^11682 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 58411)^5310 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 58411)^990 ≠ 1
      reduce_mod_char; decide


theorem prime_700933 : Nat.Prime 700933 := by
  apply lucas_primality 700933 (2 : ZMod 700933)
  · change (2 : ZMod 700933)^700932 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (700933-1) [2, 2, 3, 58411] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_58411 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 58411 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 700933)^350466 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 700933)^233644 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 700933)^12 ≠ 1
      reduce_mod_char; decide


theorem prime_4205599 : Nat.Prime 4205599 := by
  apply lucas_primality 4205599 (6 : ZMod 4205599)
  · change (6 : ZMod 4205599)^4205598 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4205599-1) [2, 3, 700933] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_700933 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 700933 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 4205599)^2102799 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 4205599)^1401866 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 4205599)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_4082671351506323 : Nat.Prime 4082671351506323 := by
  apply lucas_primality 4082671351506323 (2 : ZMod 4082671351506323)
  · change (2 : ZMod 4082671351506323)^4082671351506322 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4082671351506323-1) [2, 13229, 36691, 4205599] := (Factorization.mul prime_2 (Factorization.mul prime_13229 (Factorization.mul prime_36691 (Factorization.mul prime_4205599 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13229 ∨ q = 36691 ∨ q = 4205599 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 4082671351506323)^2041335675753161 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4082671351506323)^308615265818 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4082671351506323)^111271738342 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4082671351506323)^970770478 ≠ 1
      reduce_mod_char; decide


theorem prime_8165342703012647 : Nat.Prime 8165342703012647 := by
  apply lucas_primality 8165342703012647 (5 : ZMod 8165342703012647)
  · change (5 : ZMod 8165342703012647)^8165342703012646 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8165342703012647-1) [2, 4082671351506323] := (Factorization.mul prime_2 (Factorization.mul prime_4082671351506323 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 4082671351506323 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 8165342703012647)^4082671351506323 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 8165342703012647)^2 ≠ 1
      reduce_mod_char; decide


theorem state_304 : Certified 244522852017225786 1711659964118804073 :=
  skip_cert (n := 244522852017225784) (x := 1711659964118804075) (t := 2) state_303 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_43 (Factorization.mul prime_8165342703012647 Factorization.one)))) (by decide)

theorem state_305 : Certified 244522852017225787 1711659964118804070 :=
  jump_cert (n := 244522852017225786) (x := 1711659964118804073) state_304 (by decide) (by decide) (by decide)

theorem state_306 : Certified 244522852017225788 1711659964118804065 :=
  jump_cert (n := 244522852017225787) (x := 1711659964118804070) state_305 (by decide) (by decide) (by decide)

theorem prime_19141 : Nat.Prime 19141 := by
  apply lucas_primality 19141 (2 : ZMod 19141)
  · change (2 : ZMod 19141)^19140 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19141-1) [2, 2, 3, 5, 11, 29] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_29 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 29 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 19141)^9570 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19141)^6380 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19141)^3828 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19141)^1740 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19141)^660 ≠ 1
      reduce_mod_char; decide


theorem prime_12541 : Nat.Prime 12541 := by
  apply lucas_primality 12541 (14 : ZMod 12541)
  · change (14 : ZMod 12541)^12540 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12541-1) [2, 2, 3, 5, 11, 19] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_19 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 19 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 12541)^6270 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 12541)^4180 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 12541)^2508 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 12541)^1140 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 12541)^660 ≠ 1
      reduce_mod_char; decide


theorem prime_1479839 : Nat.Prime 1479839 := by
  apply lucas_primality 1479839 (7 : ZMod 1479839)
  · change (7 : ZMod 1479839)^1479838 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1479839-1) [2, 59, 12541] := (Factorization.mul prime_2 (Factorization.mul prime_59 (Factorization.mul prime_12541 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 59 ∨ q = 12541 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 1479839)^739919 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1479839)^25082 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1479839)^118 ≠ 1
      reduce_mod_char; decide


theorem prime_870145333 : Nat.Prime 870145333 := by
  apply lucas_primality 870145333 (2 : ZMod 870145333)
  · change (2 : ZMod 870145333)^870145332 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (870145333-1) [2, 2, 3, 7, 7, 1479839] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_1479839 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 1479839 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 870145333)^435072666 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 870145333)^290048444 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 870145333)^124306476 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 870145333)^588 ≠ 1
      reduce_mod_char; decide


theorem prime_507158507887118851 : Nat.Prime 507158507887118851 := by
  apply lucas_primality 507158507887118851 (7 : ZMod 507158507887118851)
  · change (7 : ZMod 507158507887118851)^507158507887118850 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (507158507887118851-1) [2, 3, 5, 5, 7, 29, 19141, 870145333] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_29 (Factorization.mul prime_19141 (Factorization.mul prime_870145333 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 29 ∨ q = 19141 ∨ q = 870145333 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 507158507887118851)^253579253943559425 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 507158507887118851)^169052835962372950 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 507158507887118851)^101431701577423770 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 507158507887118851)^72451215412445550 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 507158507887118851)^17488224409900650 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 507158507887118851)^26495925389850 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 507158507887118851)^582843450 ≠ 1
      reduce_mod_char; decide


theorem state_307 : Certified 244522852017225789 1711659964118804064 :=
  skip_cert (n := 244522852017225788) (x := 1711659964118804065) (t := 1) state_306 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_507158507887118851 Factorization.one)))) (by decide)

theorem state_308 : Certified 244522852017225790 1711659964118804037 :=
  jump_cert (n := 244522852017225789) (x := 1711659964118804064) state_307 (by decide) (by decide) (by decide)

theorem prime_104414927 : Nat.Prime 104414927 := by
  apply lucas_primality 104414927 (5 : ZMod 104414927)
  · change (5 : ZMod 104414927)^104414926 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (104414927-1) [2, 7, 11, 607, 1117] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_607 (Factorization.mul prime_1117 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 607 ∨ q = 1117 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 104414927)^52207463 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 104414927)^14916418 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 104414927)^9492266 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 104414927)^172018 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 104414927)^93478 ≠ 1
      reduce_mod_char; decide


theorem prime_7100215037 : Nat.Prime 7100215037 := by
  apply lucas_primality 7100215037 (2 : ZMod 7100215037)
  · change (2 : ZMod 7100215037)^7100215036 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7100215037-1) [2, 2, 17, 104414927] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_104414927 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 104414927 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 7100215037)^3550107518 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7100215037)^417659708 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7100215037)^68 ≠ 1
      reduce_mod_char; decide


theorem prime_2801 : Nat.Prime 2801 := by norm_num

theorem prime_385714507 : Nat.Prime 385714507 := by
  apply lucas_primality 385714507 (3 : ZMod 385714507)
  · change (3 : ZMod 385714507)^385714506 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (385714507-1) [2, 3, 59, 389, 2801] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_59 (Factorization.mul prime_389 (Factorization.mul prime_2801 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 59 ∨ q = 389 ∨ q = 2801 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 385714507)^192857253 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 385714507)^128571502 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 385714507)^6537534 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 385714507)^991554 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 385714507)^137706 ≠ 1
      reduce_mod_char; decide


theorem state_309 : Certified 244522852017225792 1711659964118804035 :=
  skip_cert (n := 244522852017225790) (x := 1711659964118804037) (t := 2) state_308 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_385714507 (Factorization.mul prime_7100215037 Factorization.one))) (by decide)

theorem state_310 : Certified 244522852017225793 1711659964118804030 :=
  jump_cert (n := 244522852017225792) (x := 1711659964118804035) state_309 (by decide) (by decide) (by decide)

theorem prime_62927 : Nat.Prime 62927 := by
  apply lucas_primality 62927 (5 : ZMod 62927)
  · change (5 : ZMod 62927)^62926 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (62927-1) [2, 73, 431] := (Factorization.mul prime_2 (Factorization.mul prime_73 (Factorization.mul prime_431 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 73 ∨ q = 431 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 62927)^31463 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 62927)^862 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 62927)^146 ≠ 1
      reduce_mod_char; decide


theorem prime_877871 : Nat.Prime 877871 := by
  apply lucas_primality 877871 (7 : ZMod 877871)
  · change (7 : ZMod 877871)^877870 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (877871-1) [2, 5, 7, 12541] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_12541 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 12541 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 877871)^438935 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 877871)^175574 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 877871)^125410 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 877871)^70 ≠ 1
      reduce_mod_char; decide


theorem prime_38448284738233 : Nat.Prime 38448284738233 := by
  apply lucas_primality 38448284738233 (5 : ZMod 38448284738233)
  · change (5 : ZMod 38448284738233)^38448284738232 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (38448284738233-1) [2, 2, 2, 3, 29, 62927, 877871] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_29 (Factorization.mul prime_62927 (Factorization.mul prime_877871 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 29 ∨ q = 62927 ∨ q = 877871 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 38448284738233)^19224142369116 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 38448284738233)^12816094912744 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 38448284738233)^1325802922008 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 38448284738233)^610998216 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 38448284738233)^43797192 ≠ 1
      reduce_mod_char; decide


theorem prime_5997932419164349 : Nat.Prime 5997932419164349 := by
  apply lucas_primality 5997932419164349 (2 : ZMod 5997932419164349)
  · change (2 : ZMod 5997932419164349)^5997932419164348 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5997932419164349-1) [2, 2, 3, 13, 38448284738233] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_38448284738233 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 38448284738233 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 5997932419164349)^2998966209582174 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5997932419164349)^1999310806388116 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5997932419164349)^461379416858796 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5997932419164349)^156 ≠ 1
      reduce_mod_char; decide


theorem state_311 : Certified 244522852017225795 1711659964118804028 :=
  skip_cert (n := 244522852017225793) (x := 1711659964118804030) (t := 2) state_310 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_761 (Factorization.mul prime_5997932419164349 Factorization.one))) (by decide)

theorem state_312 : Certified 244522852017225796 1711659964118804025 :=
  jump_cert (n := 244522852017225795) (x := 1711659964118804028) state_311 (by decide) (by decide) (by decide)

theorem prime_884775924103 : Nat.Prime 884775924103 := by
  apply lucas_primality 884775924103 (3 : ZMod 884775924103)
  · change (3 : ZMod 884775924103)^884775924102 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (884775924103-1) [2, 3, 7, 31, 89, 139, 163, 337] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_31 (Factorization.mul prime_89 (Factorization.mul prime_139 (Factorization.mul prime_163 (Factorization.mul prime_337 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 89 ∨ q = 139 ∨ q = 163 ∨ q = 337 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 884775924103)^442387962051 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 884775924103)^294925308034 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 884775924103)^126396560586 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 884775924103)^28541158842 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 884775924103)^9941302518 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 884775924103)^6365294418 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 884775924103)^5428073154 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 884775924103)^2625447846 ≠ 1
      reduce_mod_char; decide


theorem prime_1433 : Nat.Prime 1433 := by norm_num

theorem prime_103177 : Nat.Prime 103177 := by
  apply lucas_primality 103177 (10 : ZMod 103177)
  · change (10 : ZMod 103177)^103176 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (103177-1) [2, 2, 2, 3, 3, 1433] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_1433 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1433 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (10 : ZMod 103177)^51588 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 103177)^34392 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 103177)^72 ≠ 1
      reduce_mod_char; decide


theorem prime_15476551 : Nat.Prime 15476551 := by
  apply lucas_primality 15476551 (3 : ZMod 15476551)
  · change (3 : ZMod 15476551)^15476550 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15476551-1) [2, 3, 5, 5, 103177] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_103177 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 103177 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 15476551)^7738275 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15476551)^5158850 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15476551)^3095310 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15476551)^150 ≠ 1
      reduce_mod_char; decide


theorem state_313 : Certified 244522852030545709 1711659964105484112 :=
  skip_cert (n := 244522852017225796) (x := 1711659964118804025) (t := 13319913) state_312 (by decide) (by decide) (Factorization.mul prime_15476551 (Factorization.mul prime_884775924103 Factorization.one)) (by decide)

theorem state_314 : Certified 244522852030545710 1711659964090007561 :=
  jump_cert (n := 244522852030545709) (x := 1711659964105484112) state_313 (by decide) (by decide) (by decide)

theorem prime_332881 : Nat.Prime 332881 := by
  apply lucas_primality 332881 (11 : ZMod 332881)
  · change (11 : ZMod 332881)^332880 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (332881-1) [2, 2, 2, 2, 3, 5, 19, 73] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_19 (Factorization.mul prime_73 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 19 ∨ q = 73 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 332881)^166440 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 332881)^110960 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 332881)^66576 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 332881)^17520 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 332881)^4560 ≠ 1
      reduce_mod_char; decide


theorem prime_443 : Nat.Prime 443 := by norm_num

theorem prime_3583 : Nat.Prime 3583 := by norm_num

theorem prime_16057 : Nat.Prime 16057 := by
  apply lucas_primality 16057 (7 : ZMod 16057)
  · change (7 : ZMod 16057)^16056 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16057-1) [2, 2, 2, 3, 3, 223] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_223 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 223 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 16057)^8028 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 16057)^5352 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 16057)^72 ≠ 1
      reduce_mod_char; decide


theorem prime_41135660229463 : Nat.Prime 41135660229463 := by
  apply lucas_primality 41135660229463 (3 : ZMod 41135660229463)
  · change (3 : ZMod 41135660229463)^41135660229462 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (41135660229463-1) [2, 3, 269, 443, 3583, 16057] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_269 (Factorization.mul prime_443 (Factorization.mul prime_3583 (Factorization.mul prime_16057 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 269 ∨ q = 443 ∨ q = 3583 ∨ q = 16057 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 41135660229463)^20567830114731 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41135660229463)^13711886743154 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41135660229463)^152920669998 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41135660229463)^92857020834 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41135660229463)^11480787114 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41135660229463)^2561852166 ≠ 1
      reduce_mod_char; decide


theorem state_315 : Certified 244522852030672955 1711659964089880316 :=
  skip_cert (n := 244522852030545710) (x := 1711659964090007561) (t := 127245) state_314 (by decide) (by decide) (Factorization.mul prime_332881 (Factorization.mul prime_41135660229463 Factorization.one)) (by decide)

theorem state_316 : Certified 244522852030672956 1711659964089547435 :=
  jump_cert (n := 244522852030672955) (x := 1711659964089880316) state_315 (by decide) (by decide) (by decide)

theorem prime_449 : Nat.Prime 449 := by norm_num

theorem prime_1158309547 : Nat.Prime 1158309547 := by
  apply lucas_primality 1158309547 (2 : ZMod 1158309547)
  · change (2 : ZMod 1158309547)^1158309546 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1158309547-1) [2, 3, 89, 449, 4831] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_89 (Factorization.mul prime_449 (Factorization.mul prime_4831 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 89 ∨ q = 449 ∨ q = 4831 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1158309547)^579154773 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1158309547)^386103182 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1158309547)^13014714 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1158309547)^2579754 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1158309547)^239766 ≠ 1
      reduce_mod_char; decide


theorem prime_4633238189 : Nat.Prime 4633238189 := by
  apply lucas_primality 4633238189 (2 : ZMod 4633238189)
  · change (2 : ZMod 4633238189)^4633238188 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4633238189-1) [2, 2, 1158309547] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1158309547 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1158309547 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 4633238189)^2316619094 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4633238189)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_181622937008801 : Nat.Prime 181622937008801 := by
  apply lucas_primality 181622937008801 (3 : ZMod 181622937008801)
  · change (3 : ZMod 181622937008801)^181622937008800 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (181622937008801-1) [2, 2, 2, 2, 2, 5, 5, 7, 7, 4633238189] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_4633238189 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 4633238189 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 181622937008801)^90811468504400 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 181622937008801)^36324587401760 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 181622937008801)^25946133858400 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 181622937008801)^39200 ≠ 1
      reduce_mod_char; decide


theorem prime_91901206126453307 : Nat.Prime 91901206126453307 := by
  apply lucas_primality 91901206126453307 (2 : ZMod 91901206126453307)
  · change (2 : ZMod 91901206126453307)^91901206126453306 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (91901206126453307-1) [2, 11, 23, 181622937008801] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_23 (Factorization.mul prime_181622937008801 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 23 ∨ q = 181622937008801 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 91901206126453307)^45950603063226653 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 91901206126453307)^8354655102404846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 91901206126453307)^3995704614193622 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 91901206126453307)^506 ≠ 1
      reduce_mod_char; decide


theorem state_317 : Certified 244522852030673051 1711659964089547340 :=
  skip_cert (n := 244522852030672956) (x := 1711659964089547435) (t := 95) state_316 (by decide) (by decide) (Factorization.mul prime_149 (Factorization.mul prime_91901206126453307 Factorization.one)) (by decide)

theorem state_318 : Certified 244522852030673052 1711659964089547191 :=
  jump_cert (n := 244522852030673051) (x := 1711659964089547340) state_317 (by decide) (by decide) (by decide)

theorem state_319 : Certified 244522852030673053 1711659964089547188 :=
  jump_cert (n := 244522852030673052) (x := 1711659964089547191) state_318 (by decide) (by decide) (by decide)

theorem prime_691 : Nat.Prime 691 := by norm_num

theorem prime_5119 : Nat.Prime 5119 := by
  apply lucas_primality 5119 (3 : ZMod 5119)
  · change (3 : ZMod 5119)^5118 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5119-1) [2, 3, 853] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_853 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 853 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 5119)^2559 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5119)^1706 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5119)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_9293 : Nat.Prime 9293 := by
  apply lucas_primality 9293 (2 : ZMod 9293)
  · change (2 : ZMod 9293)^9292 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9293-1) [2, 2, 23, 101] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_23 (Factorization.mul prime_101 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 23 ∨ q = 101 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 9293)^4646 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9293)^404 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9293)^92 ≠ 1
      reduce_mod_char; decide


theorem prime_18587 : Nat.Prime 18587 := by
  apply lucas_primality 18587 (2 : ZMod 18587)
  · change (2 : ZMod 18587)^18586 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (18587-1) [2, 9293] := (Factorization.mul prime_2 (Factorization.mul prime_9293 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 9293 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 18587)^9293 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 18587)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_563 : Nat.Prime 563 := by norm_num

theorem prime_34712329 : Nat.Prime 34712329 := by
  apply lucas_primality 34712329 (17 : ZMod 34712329)
  · change (17 : ZMod 34712329)^34712328 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (34712329-1) [2, 2, 2, 3, 7, 367, 563] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_367 (Factorization.mul prime_563 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 367 ∨ q = 563 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (17 : ZMod 34712329)^17356164 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 34712329)^11570776 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 34712329)^4958904 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 34712329)^94584 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 34712329)^61656 ≠ 1
      reduce_mod_char; decide


theorem prime_19816613187903823 : Nat.Prime 19816613187903823 := by
  apply lucas_primality 19816613187903823 (3 : ZMod 19816613187903823)
  · change (3 : ZMod 19816613187903823)^19816613187903822 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19816613187903823-1) [2, 3, 5119, 18587, 34712329] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5119 (Factorization.mul prime_18587 (Factorization.mul prime_34712329 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5119 ∨ q = 18587 ∨ q = 34712329 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 19816613187903823)^9908306593951911 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19816613187903823)^6605537729301274 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19816613187903823)^3871188354738 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19816613187903823)^1066154472906 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19816613187903823)^570881118 ≠ 1
      reduce_mod_char; decide


theorem state_320 : Certified 244522852030673065 1711659964089547176 :=
  skip_cert (n := 244522852030673053) (x := 1711659964089547188) (t := 12) state_319 (by decide) (by decide) (Factorization.mul prime_691 (Factorization.mul prime_19816613187903823 Factorization.one)) (by decide)

theorem state_321 : Certified 244522852030673066 1711659964089546485 :=
  jump_cert (n := 244522852030673065) (x := 1711659964089547176) state_320 (by decide) (by decide) (by decide)

theorem prime_1621 : Nat.Prime 1621 := by norm_num

theorem prime_29179 : Nat.Prime 29179 := by
  apply lucas_primality 29179 (13 : ZMod 29179)
  · change (13 : ZMod 29179)^29178 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (29179-1) [2, 3, 3, 1621] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_1621 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1621 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (13 : ZMod 29179)^14589 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 29179)^9726 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 29179)^18 ≠ 1
      reduce_mod_char; decide


theorem prime_4339 : Nat.Prime 4339 := by norm_num

theorem prime_4911749 : Nat.Prime 4911749 := by
  apply lucas_primality 4911749 (2 : ZMod 4911749)
  · change (2 : ZMod 4911749)^4911748 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4911749-1) [2, 2, 283, 4339] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_283 (Factorization.mul prime_4339 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 283 ∨ q = 4339 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 4911749)^2455874 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4911749)^17356 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4911749)^1132 ≠ 1
      reduce_mod_char; decide


theorem prime_311210902564580383 : Nat.Prime 311210902564580383 := by
  apply lucas_primality 311210902564580383 (7 : ZMod 311210902564580383)
  · change (7 : ZMod 311210902564580383)^311210902564580382 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (311210902564580383-1) [2, 3, 7, 13, 41, 97, 29179, 4911749] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_41 (Factorization.mul prime_97 (Factorization.mul prime_29179 (Factorization.mul prime_4911749 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 41 ∨ q = 97 ∨ q = 29179 ∨ q = 4911749 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 311210902564580383)^155605451282290191 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 311210902564580383)^103736967521526794 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 311210902564580383)^44458700366368626 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 311210902564580383)^23939300197275414 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 311210902564580383)^7590509818648302 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 311210902564580383)^3208359820253406 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 311210902564580383)^10665578072058 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 311210902564580383)^63360506118 ≠ 1
      reduce_mod_char; decide


theorem prime_1244843610258321533 : Nat.Prime 1244843610258321533 := by
  apply lucas_primality 1244843610258321533 (2 : ZMod 1244843610258321533)
  · change (2 : ZMod 1244843610258321533)^1244843610258321532 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1244843610258321533-1) [2, 2, 311210902564580383] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_311210902564580383 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 311210902564580383 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 1244843610258321533)^622421805129160766 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1244843610258321533)^4 ≠ 1
      reduce_mod_char; decide


theorem state_322 : Certified 244522852030673069 1711659964089546482 :=
  skip_cert (n := 244522852030673066) (x := 1711659964089546485) (t := 3) state_321 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_1244843610258321533 Factorization.one)) (by decide)

theorem state_323 : Certified 244522852030673070 1711659964089546471 :=
  jump_cert (n := 244522852030673069) (x := 1711659964089546482) state_322 (by decide) (by decide) (by decide)

theorem state_324 : Certified 244522852030673071 1711659964089546468 :=
  jump_cert (n := 244522852030673070) (x := 1711659964089546471) state_323 (by decide) (by decide) (by decide)

theorem prime_48163 : Nat.Prime 48163 := by
  apply lucas_primality 48163 (3 : ZMod 48163)
  · change (3 : ZMod 48163)^48162 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (48163-1) [2, 3, 23, 349] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_349 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 349 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 48163)^24081 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 48163)^16054 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 48163)^2094 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 48163)^138 ≠ 1
      reduce_mod_char; decide


theorem prime_59021 : Nat.Prime 59021 := by
  apply lucas_primality 59021 (2 : ZMod 59021)
  · change (2 : ZMod 59021)^59020 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (59021-1) [2, 2, 5, 13, 227] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_227 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 13 ∨ q = 227 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 59021)^29510 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 59021)^11804 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 59021)^4540 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 59021)^260 ≠ 1
      reduce_mod_char; decide


theorem prime_5685256847 : Nat.Prime 5685256847 := by
  apply lucas_primality 5685256847 (5 : ZMod 5685256847)
  · change (5 : ZMod 5685256847)^5685256846 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5685256847-1) [2, 48163, 59021] := (Factorization.mul prime_2 (Factorization.mul prime_48163 (Factorization.mul prime_59021 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 48163 ∨ q = 59021 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 5685256847)^2842628423 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5685256847)^118042 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5685256847)^96326 ≠ 1
      reduce_mod_char; decide


theorem state_325 : Certified 244522852030673130 1711659964089546409 :=
  skip_cert (n := 244522852030673071) (x := 1711659964089546468) (t := 59) state_324 (by decide) (by decide) (Factorization.mul prime_163 (Factorization.mul prime_163 (Factorization.mul prime_269 (Factorization.mul prime_337 (Factorization.mul prime_5685256847 Factorization.one))))) (by decide)

theorem state_326 : Certified 244522852030673131 1711659964089546072 :=
  jump_cert (n := 244522852030673130) (x := 1711659964089546409) state_325 (by decide) (by decide) (by decide)

theorem prime_937 : Nat.Prime 937 := by norm_num

theorem prime_3767 : Nat.Prime 3767 := by norm_num

theorem prime_7059359 : Nat.Prime 7059359 := by
  apply lucas_primality 7059359 (13 : ZMod 7059359)
  · change (13 : ZMod 7059359)^7059358 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7059359-1) [2, 937, 3767] := (Factorization.mul prime_2 (Factorization.mul prime_937 (Factorization.mul prime_3767 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 937 ∨ q = 3767 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (13 : ZMod 7059359)^3529679 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 7059359)^7534 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 7059359)^1874 ≠ 1
      reduce_mod_char; decide


theorem prime_131221 : Nat.Prime 131221 := by
  apply lucas_primality 131221 (2 : ZMod 131221)
  · change (2 : ZMod 131221)^131220 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (131221-1) [2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 Factorization.one)))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 131221)^65610 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 131221)^43740 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 131221)^26244 ≠ 1
      reduce_mod_char; decide


theorem prime_9901 : Nat.Prime 9901 := by
  apply lucas_primality 9901 (2 : ZMod 9901)
  · change (2 : ZMod 9901)^9900 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9901-1) [2, 2, 3, 3, 5, 5, 11] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_11 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 9901)^4950 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9901)^3300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9901)^1980 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9901)^900 ≠ 1
      reduce_mod_char; decide


theorem state_327 : Certified 244522852030673853 1711659964089545350 :=
  skip_cert (n := 244522852030673131) (x := 1711659964089546072) (t := 722) state_326 (by decide) (by decide) (Factorization.mul prime_1493 (Factorization.mul prime_9901 (Factorization.mul prime_131221 (Factorization.mul prime_7059359 Factorization.one)))) (by decide)

theorem state_328 : Certified 244522852030673854 1711659964089543857 :=
  jump_cert (n := 244522852030673853) (x := 1711659964089545350) state_327 (by decide) (by decide) (by decide)

theorem prime_1006303 : Nat.Prime 1006303 := by
  apply lucas_primality 1006303 (3 : ZMod 1006303)
  · change (3 : ZMod 1006303)^1006302 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1006303-1) [2, 3, 11, 79, 193] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_79 (Factorization.mul prime_193 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 79 ∨ q = 193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 1006303)^503151 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1006303)^335434 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1006303)^91482 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1006303)^12738 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1006303)^5214 ≠ 1
      reduce_mod_char; decide


theorem prime_1823 : Nat.Prime 1823 := by norm_num

theorem prime_42223 : Nat.Prime 42223 := by
  apply lucas_primality 42223 (5 : ZMod 42223)
  · change (5 : ZMod 42223)^42222 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (42223-1) [2, 3, 31, 227] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_227 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 227 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 42223)^21111 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 42223)^14074 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 42223)^1362 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 42223)^186 ≠ 1
      reduce_mod_char; decide


theorem prime_19551022367 : Nat.Prime 19551022367 := by
  apply lucas_primality 19551022367 (5 : ZMod 19551022367)
  · change (5 : ZMod 19551022367)^19551022366 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19551022367-1) [2, 127, 1823, 42223] := (Factorization.mul prime_2 (Factorization.mul prime_127 (Factorization.mul prime_1823 (Factorization.mul prime_42223 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 127 ∨ q = 1823 ∨ q = 42223 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 19551022367)^9775511183 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 19551022367)^153945058 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 19551022367)^10724642 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 19551022367)^463042 ≠ 1
      reduce_mod_char; decide


theorem prime_157394019687833609 : Nat.Prime 157394019687833609 := by
  apply lucas_primality 157394019687833609 (3 : ZMod 157394019687833609)
  · change (3 : ZMod 157394019687833609)^157394019687833608 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (157394019687833609-1) [2, 2, 2, 1006303, 19551022367] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1006303 (Factorization.mul prime_19551022367 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1006303 ∨ q = 19551022367 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 157394019687833609)^78697009843916804 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 157394019687833609)^156408178936 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 157394019687833609)^8050424 ≠ 1
      reduce_mod_char; decide


theorem state_329 : Certified 244522852030673855 1711659964089543856 :=
  skip_cert (n := 244522852030673854) (x := 1711659964089543857) (t := 1) state_328 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_29 (Factorization.mul prime_157394019687833609 Factorization.one))) (by decide)

theorem state_330 : Certified 244522852030673856 1711659964089543827 :=
  jump_cert (n := 244522852030673855) (x := 1711659964089543856) state_329 (by decide) (by decide) (by decide)

theorem prime_46861 : Nat.Prime 46861 := by
  apply lucas_primality 46861 (6 : ZMod 46861)
  · change (6 : ZMod 46861)^46860 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (46861-1) [2, 2, 3, 5, 11, 71] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_71 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 71 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 46861)^23430 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 46861)^15620 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 46861)^9372 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 46861)^4260 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 46861)^660 ≠ 1
      reduce_mod_char; decide


theorem prime_1279 : Nat.Prime 1279 := by norm_num

theorem prime_7228909 : Nat.Prime 7228909 := by
  apply lucas_primality 7228909 (2 : ZMod 7228909)
  · change (2 : ZMod 7228909)^7228908 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7228909-1) [2, 2, 3, 3, 157, 1279] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_157 (Factorization.mul prime_1279 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 157 ∨ q = 1279 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 7228909)^3614454 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7228909)^2409636 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7228909)^46044 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7228909)^5652 ≠ 1
      reduce_mod_char; decide


theorem prime_6318066467 : Nat.Prime 6318066467 := by
  apply lucas_primality 6318066467 (2 : ZMod 6318066467)
  · change (2 : ZMod 6318066467)^6318066466 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6318066467-1) [2, 19, 23, 7228909] := (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_23 (Factorization.mul prime_7228909 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 23 ∨ q = 7228909 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 6318066467)^3159033233 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6318066467)^332529814 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6318066467)^274698542 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6318066467)^874 ≠ 1
      reduce_mod_char; decide


theorem prime_370088640887608751 : Nat.Prime 370088640887608751 := by
  apply lucas_primality 370088640887608751 (11 : ZMod 370088640887608751)
  · change (11 : ZMod 370088640887608751)^370088640887608750 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (370088640887608751-1) [2, 5, 5, 5, 5, 46861, 6318066467] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_46861 (Factorization.mul prime_6318066467 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 46861 ∨ q = 6318066467 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 370088640887608751)^185044320443804375 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 370088640887608751)^74017728177521750 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 370088640887608751)^7897583083750 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 370088640887608751)^58576250 ≠ 1
      reduce_mod_char; decide


theorem state_331 : Certified 244522852030673876 1711659964089543807 :=
  skip_cert (n := 244522852030673856) (x := 1711659964089543827) (t := 20) state_330 (by decide) (by decide) (Factorization.mul prime_37 (Factorization.mul prime_370088640887608751 Factorization.one)) (by decide)

theorem state_332 : Certified 244522852030673877 1711659964089543770 :=
  jump_cert (n := 244522852030673876) (x := 1711659964089543807) state_331 (by decide) (by decide) (by decide)

theorem state_333 : Certified 244522852030673878 1711659964089543765 :=
  jump_cert (n := 244522852030673877) (x := 1711659964089543770) state_332 (by decide) (by decide) (by decide)

theorem prime_1583 : Nat.Prime 1583 := by norm_num

theorem prime_3461 : Nat.Prime 3461 := by norm_num

theorem prime_2887 : Nat.Prime 2887 := by norm_num

theorem prime_11549 : Nat.Prime 11549 := by
  apply lucas_primality 11549 (2 : ZMod 11549)
  · change (2 : ZMod 11549)^11548 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11549-1) [2, 2, 2887] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2887 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2887 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 11549)^5774 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11549)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_651471512100553 : Nat.Prime 651471512100553 := by
  apply lucas_primality 651471512100553 (5 : ZMod 651471512100553)
  · change (5 : ZMod 651471512100553)^651471512100552 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (651471512100553-1) [2, 2, 2, 3, 3, 11, 13, 1583, 3461, 11549] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_13 (Factorization.mul prime_1583 (Factorization.mul prime_3461 (Factorization.mul prime_11549 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 13 ∨ q = 1583 ∨ q = 3461 ∨ q = 11549 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 651471512100553)^325735756050276 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 651471512100553)^217157170700184 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 651471512100553)^59224682918232 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 651471512100553)^50113193238504 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 651471512100553)^411542332344 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 651471512100553)^188232161832 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 651471512100553)^56409343848 ≠ 1
      reduce_mod_char; decide


theorem prime_21019 : Nat.Prime 21019 := by
  apply lucas_primality 21019 (2 : ZMod 21019)
  · change (2 : ZMod 21019)^21018 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21019-1) [2, 3, 31, 113] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_113 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 113 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 21019)^10509 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21019)^7006 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21019)^678 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21019)^186 ≠ 1
      reduce_mod_char; decide


theorem state_334 : Certified 244522852030688987 1711659964089528656 :=
  skip_cert (n := 244522852030673878) (x := 1711659964089543765) (t := 15109) state_333 (by decide) (by decide) (Factorization.mul prime_21019 (Factorization.mul prime_651471512100553 Factorization.one)) (by decide)

theorem state_335 : Certified 244522852030688988 1711659964089507637 :=
  jump_cert (n := 244522852030688987) (x := 1711659964089528656) state_334 (by decide) (by decide) (by decide)

theorem prime_2333 : Nat.Prime 2333 := by norm_num

theorem prime_1093 : Nat.Prime 1093 := by norm_num

theorem prime_10266909691 : Nat.Prime 10266909691 := by
  apply lucas_primality 10266909691 (3 : ZMod 10266909691)
  · change (3 : ZMod 10266909691)^10266909690 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10266909691-1) [2, 3, 5, 353, 887, 1093] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_353 (Factorization.mul prime_887 (Factorization.mul prime_1093 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 353 ∨ q = 887 ∨ q = 1093 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 10266909691)^5133454845 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10266909691)^3422303230 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10266909691)^2053381938 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10266909691)^29084730 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10266909691)^11574870 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 10266909691)^9393330 ≠ 1
      reduce_mod_char; decide


theorem prime_102669096911 : Nat.Prime 102669096911 := by
  apply lucas_primality 102669096911 (17 : ZMod 102669096911)
  · change (17 : ZMod 102669096911)^102669096910 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (102669096911-1) [2, 5, 10266909691] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_10266909691 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 10266909691 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (17 : ZMod 102669096911)^51334548455 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 102669096911)^20533819382 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 102669096911)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_34491888445444273 : Nat.Prime 34491888445444273 := by
  apply lucas_primality 34491888445444273 (10 : ZMod 34491888445444273)
  · change (10 : ZMod 34491888445444273)^34491888445444272 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (34491888445444273-1) [2, 2, 2, 2, 3, 3, 2333, 102669096911] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_2333 (Factorization.mul prime_102669096911 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2333 ∨ q = 102669096911 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 34491888445444273)^17245944222722136 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 34491888445444273)^11497296148481424 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 34491888445444273)^14784349955184 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 34491888445444273)^335952 ≠ 1
      reduce_mod_char; decide


theorem state_336 : Certified 244522852030689056 1711659964089507569 :=
  skip_cert (n := 244522852030688988) (x := 1711659964089507637) (t := 68) state_335 (by decide) (by decide) (Factorization.mul prime_397 (Factorization.mul prime_34491888445444273 Factorization.one)) (by decide)

theorem state_337 : Certified 244522852030689057 1711659964089507172 :=
  jump_cert (n := 244522852030689056) (x := 1711659964089507569) state_336 (by decide) (by decide) (by decide)

theorem prime_2311 : Nat.Prime 2311 := by norm_num

theorem prime_541920257 : Nat.Prime 541920257 := by
  apply lucas_primality 541920257 (3 : ZMod 541920257)
  · change (3 : ZMod 541920257)^541920256 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (541920257-1) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 229, 2311] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_229 (Factorization.mul prime_2311 Factorization.one))))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 229 ∨ q = 2311 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 541920257)^270960128 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 541920257)^2366464 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 541920257)^234496 ≠ 1
      reduce_mod_char; decide


theorem prime_2143 : Nat.Prime 2143 := by norm_num

theorem prime_8573 : Nat.Prime 8573 := by
  apply lucas_primality 8573 (2 : ZMod 8573)
  · change (2 : ZMod 8573)^8572 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8573-1) [2, 2, 2143] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2143 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2143 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 8573)^4286 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8573)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_51439 : Nat.Prime 51439 := by
  apply lucas_primality 51439 (3 : ZMod 51439)
  · change (3 : ZMod 51439)^51438 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (51439-1) [2, 3, 8573] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_8573 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 8573 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 51439)^25719 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 51439)^17146 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 51439)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_2791 : Nat.Prime 2791 := by norm_num

theorem prime_61403 : Nat.Prime 61403 := by
  apply lucas_primality 61403 (2 : ZMod 61403)
  · change (2 : ZMod 61403)^61402 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (61403-1) [2, 11, 2791] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_2791 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 2791 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 61403)^30701 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 61403)^5582 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 61403)^22 ≠ 1
      reduce_mod_char; decide


theorem prime_25268071337 : Nat.Prime 25268071337 := by
  apply lucas_primality 25268071337 (3 : ZMod 25268071337)
  · change (3 : ZMod 25268071337)^25268071336 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (25268071337-1) [2, 2, 2, 51439, 61403] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_51439 (Factorization.mul prime_61403 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 51439 ∨ q = 61403 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 25268071337)^12634035668 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 25268071337)^491224 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 25268071337)^411512 ≠ 1
      reduce_mod_char; decide


theorem state_338 : Certified 244522852082764560 1711659964037431669 :=
  skip_cert (n := 244522852030689057) (x := 1711659964089507172) (t := 52075503) state_337 (by decide) (by decide) (Factorization.mul prime_541920257 (Factorization.mul prime_25268071337 Factorization.one)) (by decide)

theorem state_339 : Certified 244522852082764561 1711659963495511412 :=
  jump_cert (n := 244522852082764560) (x := 1711659964037431669) state_338 (by decide) (by decide) (by decide)

theorem prime_11749289 : Nat.Prime 11749289 := by
  apply lucas_primality 11749289 (3 : ZMod 11749289)
  · change (3 : ZMod 11749289)^11749288 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11749289-1) [2, 2, 2, 41, 113, 317] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_41 (Factorization.mul prime_113 (Factorization.mul prime_317 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 41 ∨ q = 113 ∨ q = 317 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 11749289)^5874644 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11749289)^286568 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11749289)^103976 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11749289)^37064 ≠ 1
      reduce_mod_char; decide


theorem prime_2702336471 : Nat.Prime 2702336471 := by
  apply lucas_primality 2702336471 (14 : ZMod 2702336471)
  · change (14 : ZMod 2702336471)^2702336470 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2702336471-1) [2, 5, 23, 11749289] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_23 (Factorization.mul prime_11749289 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 23 ∨ q = 11749289 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (14 : ZMod 2702336471)^1351168235 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 2702336471)^540467294 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 2702336471)^117492890 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 2702336471)^230 ≠ 1
      reduce_mod_char; decide


theorem state_340 : Certified 244522852082764563 1711659963495511410 :=
  skip_cert (n := 244522852082764561) (x := 1711659963495511412) (t := 2) state_339 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_23 (Factorization.mul prime_41 (Factorization.mul prime_113 (Factorization.mul prime_131 (Factorization.mul prime_2702336471 Factorization.one)))))))) (by decide)

theorem state_341 : Certified 244522852082764564 1711659963495511407 :=
  jump_cert (n := 244522852082764563) (x := 1711659963495511410) state_340 (by decide) (by decide) (by decide)

theorem prime_9109 : Nat.Prime 9109 := by
  apply lucas_primality 9109 (10 : ZMod 9109)
  · change (10 : ZMod 9109)^9108 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9109-1) [2, 2, 3, 3, 11, 23] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_23 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 23 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 9109)^4554 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 9109)^3036 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 9109)^828 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 9109)^396 ≠ 1
      reduce_mod_char; decide


theorem prime_7433 : Nat.Prime 7433 := by
  apply lucas_primality 7433 (3 : ZMod 7433)
  · change (3 : ZMod 7433)^7432 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7433-1) [2, 2, 2, 929] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_929 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 929 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 7433)^3716 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7433)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_11015707 : Nat.Prime 11015707 := by
  apply lucas_primality 11015707 (3 : ZMod 11015707)
  · change (3 : ZMod 11015707)^11015706 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11015707-1) [2, 3, 13, 19, 7433] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_19 (Factorization.mul prime_7433 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 19 ∨ q = 7433 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 11015707)^5507853 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11015707)^3671902 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11015707)^847362 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11015707)^579774 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11015707)^1482 ≠ 1
      reduce_mod_char; decide


theorem prime_1747 : Nat.Prime 1747 := by norm_num

theorem prime_17471 : Nat.Prime 17471 := by
  apply lucas_primality 17471 (11 : ZMod 17471)
  · change (11 : ZMod 17471)^17470 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (17471-1) [2, 5, 1747] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_1747 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 1747 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (11 : ZMod 17471)^8735 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 17471)^3494 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 17471)^10 ≠ 1
      reduce_mod_char; decide


theorem state_342 : Certified 244522852082764566 1711659963495511405 :=
  skip_cert (n := 244522852082764564) (x := 1711659963495511407) (t := 2) state_341 (by decide) (by decide) (Factorization.mul prime_73 (Factorization.mul prime_107 (Factorization.mul prime_9109 (Factorization.mul prime_17471 (Factorization.mul prime_11015707 Factorization.one))))) (by decide)

theorem state_343 : Certified 244522852082764567 1711659963495511332 :=
  jump_cert (n := 244522852082764566) (x := 1711659963495511405) state_342 (by decide) (by decide) (by decide)

theorem prime_459611 : Nat.Prime 459611 := by
  apply lucas_primality 459611 (6 : ZMod 459611)
  · change (6 : ZMod 459611)^459610 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (459611-1) [2, 5, 19, 41, 59] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_19 (Factorization.mul prime_41 (Factorization.mul prime_59 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 19 ∨ q = 41 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 459611)^229805 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 459611)^91922 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 459611)^24190 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 459611)^11210 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 459611)^7790 ≠ 1
      reduce_mod_char; decide


theorem prime_4409 : Nat.Prime 4409 := by norm_num

theorem prime_8819 : Nat.Prime 8819 := by
  apply lucas_primality 8819 (2 : ZMod 8819)
  · change (2 : ZMod 8819)^8818 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8819-1) [2, 4409] := (Factorization.mul prime_2 (Factorization.mul prime_4409 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 4409 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 8819)^4409 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8819)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_337397303 : Nat.Prime 337397303 := by
  apply lucas_primality 337397303 (5 : ZMod 337397303)
  · change (5 : ZMod 337397303)^337397302 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (337397303-1) [2, 11, 37, 47, 8819] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_37 (Factorization.mul prime_47 (Factorization.mul prime_8819 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 37 ∨ q = 47 ∨ q = 8819 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 337397303)^168698651 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 337397303)^30672482 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 337397303)^9118846 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 337397303)^7178666 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 337397303)^38258 ≠ 1
      reduce_mod_char; decide


theorem state_344 : Certified 244522852082764580 1711659963495511319 :=
  skip_cert (n := 244522852082764567) (x := 1711659963495511332) (t := 13) state_343 (by decide) (by decide) (Factorization.mul prime_227 (Factorization.mul prime_389 (Factorization.mul prime_459611 (Factorization.mul prime_337397303 Factorization.one)))) (by decide)

theorem state_345 : Certified 244522852082764581 1711659963495510930 :=
  jump_cert (n := 244522852082764580) (x := 1711659963495511319) state_344 (by decide) (by decide) (by decide)

theorem state_346 : Certified 244522852082764582 1711659963495510897 :=
  jump_cert (n := 244522852082764581) (x := 1711659963495510930) state_345 (by decide) (by decide) (by decide)

theorem prime_601 : Nat.Prime 601 := by norm_num

theorem prime_25243 : Nat.Prime 25243 := by
  apply lucas_primality 25243 (2 : ZMod 25243)
  · change (2 : ZMod 25243)^25242 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (25243-1) [2, 3, 7, 601] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_601 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 601 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 25243)^12621 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 25243)^8414 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 25243)^3606 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 25243)^42 ≠ 1
      reduce_mod_char; decide


theorem prime_34403 : Nat.Prime 34403 := by
  apply lucas_primality 34403 (2 : ZMod 34403)
  · change (2 : ZMod 34403)^34402 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (34403-1) [2, 103, 167] := (Factorization.mul prime_2 (Factorization.mul prime_103 (Factorization.mul prime_167 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 103 ∨ q = 167 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 34403)^17201 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 34403)^334 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 34403)^206 ≠ 1
      reduce_mod_char; decide


theorem prime_206419 : Nat.Prime 206419 := by
  apply lucas_primality 206419 (2 : ZMod 206419)
  · change (2 : ZMod 206419)^206418 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (206419-1) [2, 3, 34403] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_34403 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 34403 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 206419)^103209 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 206419)^68806 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 206419)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_49127723 : Nat.Prime 49127723 := by
  apply lucas_primality 49127723 (2 : ZMod 49127723)
  · change (2 : ZMod 49127723)^49127722 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (49127723-1) [2, 7, 17, 206419] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_17 (Factorization.mul prime_206419 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 17 ∨ q = 206419 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 49127723)^24563861 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 49127723)^7018246 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 49127723)^2889866 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 49127723)^238 ≠ 1
      reduce_mod_char; decide


theorem prime_45204874318451 : Nat.Prime 45204874318451 := by
  apply lucas_primality 45204874318451 (2 : ZMod 45204874318451)
  · change (2 : ZMod 45204874318451)^45204874318450 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (45204874318451-1) [2, 5, 5, 7, 11, 239, 49127723] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_239 (Factorization.mul prime_49127723 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 239 ∨ q = 49127723 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 45204874318451)^22602437159225 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45204874318451)^9040974863690 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45204874318451)^6457839188350 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45204874318451)^4109534028950 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45204874318451)^189141733550 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45204874318451)^920150 ≠ 1
      reduce_mod_char; decide


theorem prime_542458491821413 : Nat.Prime 542458491821413 := by
  apply lucas_primality 542458491821413 (2 : ZMod 542458491821413)
  · change (2 : ZMod 542458491821413)^542458491821412 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (542458491821413-1) [2, 2, 3, 45204874318451] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_45204874318451 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 45204874318451 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 542458491821413)^271229245910706 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 542458491821413)^180819497273804 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 542458491821413)^12 ≠ 1
      reduce_mod_char; decide


theorem state_347 : Certified 244522852082779392 1711659963495496087 :=
  skip_cert (n := 244522852082764582) (x := 1711659963495510897) (t := 14810) state_346 (by decide) (by decide) (Factorization.mul prime_25243 (Factorization.mul prime_542458491821413 Factorization.one)) (by decide)

theorem state_348 : Certified 244522852082779393 1711659963495470844 :=
  jump_cert (n := 244522852082779392) (x := 1711659963495496087) state_347 (by decide) (by decide) (by decide)

theorem prime_2083 : Nat.Prime 2083 := by norm_num

theorem prime_4089697 : Nat.Prime 4089697 := by
  apply lucas_primality 4089697 (10 : ZMod 4089697)
  · change (10 : ZMod 4089697)^4089696 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4089697-1) [2, 2, 2, 2, 2, 3, 13, 29, 113] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_29 (Factorization.mul prime_113 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 29 ∨ q = 113 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 4089697)^2044848 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 4089697)^1363232 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 4089697)^314592 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 4089697)^141024 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 4089697)^36192 ≠ 1
      reduce_mod_char; decide


theorem prime_4678613369 : Nat.Prime 4678613369 := by
  apply lucas_primality 4678613369 (3 : ZMod 4678613369)
  · change (3 : ZMod 4678613369)^4678613368 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4678613369-1) [2, 2, 2, 11, 13, 4089697] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_13 (Factorization.mul prime_4089697 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 13 ∨ q = 4089697 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 4678613369)^2339306684 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4678613369)^425328488 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4678613369)^359893336 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 4678613369)^1144 ≠ 1
      reduce_mod_char; decide


theorem prime_2105039155887433 : Nat.Prime 2105039155887433 := by
  apply lucas_primality 2105039155887433 (5 : ZMod 2105039155887433)
  · change (5 : ZMod 2105039155887433)^2105039155887432 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2105039155887433-1) [2, 2, 2, 3, 3, 3, 2083, 4678613369] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_2083 (Factorization.mul prime_4678613369 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2083 ∨ q = 4678613369 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 2105039155887433)^1052519577943716 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2105039155887433)^701679718629144 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2105039155887433)^1010580487704 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 2105039155887433)^449928 ≠ 1
      reduce_mod_char; decide


theorem state_349 : Certified 244522852082779397 1711659963495470840 :=
  skip_cert (n := 244522852082779393) (x := 1711659963495470844) (t := 4) state_348 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_1301 (Factorization.mul prime_2105039155887433 Factorization.one))) (by decide)

theorem state_350 : Certified 244522852082779398 1711659963495470835 :=
  jump_cert (n := 244522852082779397) (x := 1711659963495470840) state_349 (by decide) (by decide) (by decide)

theorem state_351 : Certified 244522852082779399 1711659963495470802 :=
  jump_cert (n := 244522852082779398) (x := 1711659963495470835) state_350 (by decide) (by decide) (by decide)

theorem prime_1663 : Nat.Prime 1663 := by norm_num

theorem prime_1802693 : Nat.Prime 1802693 := by
  apply lucas_primality 1802693 (2 : ZMod 1802693)
  · change (2 : ZMod 1802693)^1802692 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1802693-1) [2, 2, 271, 1663] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_271 (Factorization.mul prime_1663 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 271 ∨ q = 1663 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 1802693)^901346 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1802693)^6652 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1802693)^1084 ≠ 1
      reduce_mod_char; decide


theorem prime_2939 : Nat.Prime 2939 := by norm_num

theorem prime_5879 : Nat.Prime 5879 := by
  apply lucas_primality 5879 (11 : ZMod 5879)
  · change (11 : ZMod 5879)^5878 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5879-1) [2, 2939] := (Factorization.mul prime_2 (Factorization.mul prime_2939 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2939 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (11 : ZMod 5879)^2939 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 5879)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_9888479 : Nat.Prime 9888479 := by
  apply lucas_primality 9888479 (19 : ZMod 9888479)
  · change (19 : ZMod 9888479)^9888478 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9888479-1) [2, 29, 29, 5879] := (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_29 (Factorization.mul prime_5879 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 5879 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (19 : ZMod 9888479)^4944239 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 9888479)^340982 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 9888479)^1682 ≠ 1
      reduce_mod_char; decide


theorem prime_633001094707 : Nat.Prime 633001094707 := by
  apply lucas_primality 633001094707 (3 : ZMod 633001094707)
  · change (3 : ZMod 633001094707)^633001094706 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (633001094707-1) [2, 3, 47, 227, 9888479] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_47 (Factorization.mul prime_227 (Factorization.mul prime_9888479 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 47 ∨ q = 227 ∨ q = 9888479 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 633001094707)^316500547353 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 633001094707)^211000364902 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 633001094707)^13468108398 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 633001094707)^2788551078 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 633001094707)^64014 ≠ 1
      reduce_mod_char; decide


theorem prime_13693279709047751413 : Nat.Prime 13693279709047751413 := by
  apply lucas_primality 13693279709047751413 (5 : ZMod 13693279709047751413)
  · change (5 : ZMod 13693279709047751413)^13693279709047751412 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13693279709047751413-1) [2, 2, 3, 1802693, 633001094707] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1802693 (Factorization.mul prime_633001094707 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1802693 ∨ q = 633001094707 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 13693279709047751413)^6846639854523875706 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13693279709047751413)^4564426569682583804 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13693279709047751413)^7596013136484 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13693279709047751413)^21632316 ≠ 1
      reduce_mod_char; decide


theorem state_352 : Certified 1956182815578250201 0 :=
  skip_cert (n := 244522852082779399) (x := 1711659963495470802) (t := 1711659963495470802) state_351 (by decide) (by decide) (Factorization.mul prime_13693279709047751413 Factorization.one) (by decide)

theorem state_353 : Certified 1956182815578250202 13693279709047751413 :=
  restart_cert (n := 1956182815578250201) state_352 (by decide) (fun _ => prime_13693279709047751413)

theorem prime_3573738851 : Nat.Prime 3573738851 := by
  apply lucas_primality 3573738851 (6 : ZMod 3573738851)
  · change (6 : ZMod 3573738851)^3573738850 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3573738851-1) [2, 5, 5, 11, 23, 23, 71, 173] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_23 (Factorization.mul prime_23 (Factorization.mul prime_71 (Factorization.mul prime_173 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 23 ∨ q = 71 ∨ q = 173 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 3573738851)^1786869425 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3573738851)^714747770 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3573738851)^324885350 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3573738851)^155379950 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3573738851)^50334350 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 3573738851)^20657450 ≠ 1
      reduce_mod_char; decide


theorem prime_150097031743 : Nat.Prime 150097031743 := by
  apply lucas_primality 150097031743 (3 : ZMod 150097031743)
  · change (3 : ZMod 150097031743)^150097031742 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (150097031743-1) [2, 3, 7, 3573738851] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_3573738851 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 3573738851 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 150097031743)^75048515871 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 150097031743)^50032343914 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 150097031743)^21442433106 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 150097031743)^42 ≠ 1
      reduce_mod_char; decide


theorem prime_70845798982697 : Nat.Prime 70845798982697 := by
  apply lucas_primality 70845798982697 (3 : ZMod 70845798982697)
  · change (3 : ZMod 70845798982697)^70845798982696 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (70845798982697-1) [2, 2, 2, 59, 150097031743] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_59 (Factorization.mul prime_150097031743 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 59 ∨ q = 150097031743 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 70845798982697)^35422899491348 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 70845798982697)^1200776253944 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 70845798982697)^472 ≠ 1
      reduce_mod_char; decide


theorem prime_57269 : Nat.Prime 57269 := by
  apply lucas_primality 57269 (2 : ZMod 57269)
  · change (2 : ZMod 57269)^57268 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (57269-1) [2, 2, 103, 139] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_103 (Factorization.mul prime_139 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 103 ∨ q = 139 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 57269)^28634 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 57269)^556 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 57269)^412 ≠ 1
      reduce_mod_char; decide


theorem state_354 : Certified 1956182815578250203 13693279709047751412 :=
  skip_cert (n := 1956182815578250202) (x := 13693279709047751413) (t := 1) state_353 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_57269 (Factorization.mul prime_70845798982697 Factorization.one))))) (by decide)

theorem state_355 : Certified 1956182815578250204 13693279709047751409 :=
  jump_cert (n := 1956182815578250203) (x := 13693279709047751412) state_354 (by decide) (by decide) (by decide)

theorem prime_20117 : Nat.Prime 20117 := by
  apply lucas_primality 20117 (2 : ZMod 20117)
  · change (2 : ZMod 20117)^20116 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20117-1) [2, 2, 47, 107] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_47 (Factorization.mul prime_107 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 47 ∨ q = 107 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 20117)^10058 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20117)^428 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20117)^188 ≠ 1
      reduce_mod_char; decide


theorem prime_31139587109 : Nat.Prime 31139587109 := by
  apply lucas_primality 31139587109 (2 : ZMod 31139587109)
  · change (2 : ZMod 31139587109)^31139587108 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (31139587109-1) [2, 2, 7, 59, 937, 20117] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_59 (Factorization.mul prime_937 (Factorization.mul prime_20117 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 59 ∨ q = 937 ∨ q = 20117 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 31139587109)^15569793554 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31139587109)^4448512444 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31139587109)^527789612 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31139587109)^33233284 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31139587109)^1547924 ≠ 1
      reduce_mod_char; decide


theorem prime_62279174219 : Nat.Prime 62279174219 := by
  apply lucas_primality 62279174219 (2 : ZMod 62279174219)
  · change (2 : ZMod 62279174219)^62279174218 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (62279174219-1) [2, 31139587109] := (Factorization.mul prime_2 (Factorization.mul prime_31139587109 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 31139587109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 62279174219)^31139587109 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 62279174219)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_11621 : Nat.Prime 11621 := by
  apply lucas_primality 11621 (2 : ZMod 11621)
  · change (2 : ZMod 11621)^11620 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11621-1) [2, 2, 5, 7, 83] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_83 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 83 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 11621)^5810 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11621)^2324 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11621)^1660 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11621)^140 ≠ 1
      reduce_mod_char; decide


theorem prime_879477281 : Nat.Prime 879477281 := by
  apply lucas_primality 879477281 (6 : ZMod 879477281)
  · change (6 : ZMod 879477281)^879477280 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (879477281-1) [2, 2, 2, 2, 2, 5, 11, 43, 11621] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_43 (Factorization.mul prime_11621 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 43 ∨ q = 11621 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 879477281)^439738640 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 879477281)^175895456 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 879477281)^79952480 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 879477281)^20452960 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 879477281)^75680 ≠ 1
      reduce_mod_char; decide


theorem prime_1758954563 : Nat.Prime 1758954563 := by
  apply lucas_primality 1758954563 (2 : ZMod 1758954563)
  · change (2 : ZMod 1758954563)^1758954562 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1758954563-1) [2, 879477281] := (Factorization.mul prime_2 (Factorization.mul prime_879477281 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 879477281 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 1758954563)^879477281 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1758954563)^2 ≠ 1
      reduce_mod_char; decide


theorem state_356 : Certified 1956182816237858162 13693279708388143451 :=
  skip_cert (n := 1956182815578250204) (x := 13693279709047751409) (t := 659607958) state_355 (by decide) (by decide) (Factorization.mul prime_1758954563 (Factorization.mul prime_62279174219 Factorization.one)) (by decide)

theorem state_357 : Certified 1956182816237858163 13693279706629188888 :=
  jump_cert (n := 1956182816237858162) (x := 13693279708388143451) state_356 (by decide) (by decide) (by decide)

theorem state_358 : Certified 1956182816237858164 13693279706629188885 :=
  jump_cert (n := 1956182816237858163) (x := 13693279706629188888) state_357 (by decide) (by decide) (by decide)

theorem prime_1153 : Nat.Prime 1153 := by norm_num

theorem prime_15013 : Nat.Prime 15013 := by
  apply lucas_primality 15013 (2 : ZMod 15013)
  · change (2 : ZMod 15013)^15012 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15013-1) [2, 2, 3, 3, 3, 139] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_139 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 139 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 15013)^7506 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15013)^5004 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15013)^108 ≠ 1
      reduce_mod_char; decide


theorem prime_484201 : Nat.Prime 484201 := by
  apply lucas_primality 484201 (17 : ZMod 484201)
  · change (17 : ZMod 484201)^484200 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (484201-1) [2, 2, 2, 3, 3, 5, 5, 269] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_269 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 269 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (17 : ZMod 484201)^242100 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 484201)^161400 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 484201)^96840 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 484201)^1800 ≠ 1
      reduce_mod_char; decide


theorem prime_144291899 : Nat.Prime 144291899 := by
  apply lucas_primality 144291899 (2 : ZMod 144291899)
  · change (2 : ZMod 144291899)^144291898 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (144291899-1) [2, 149, 484201] := (Factorization.mul prime_2 (Factorization.mul prime_149 (Factorization.mul prime_484201 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 149 ∨ q = 484201 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 144291899)^72145949 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 144291899)^968402 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 144291899)^298 ≠ 1
      reduce_mod_char; decide


theorem state_359 : Certified 1956182816237858209 13693279706629188840 :=
  skip_cert (n := 1956182816237858164) (x := 13693279706629188885) (t := 45) state_358 (by decide) (by decide) (Factorization.mul prime_61 (Factorization.mul prime_719 (Factorization.mul prime_1153 (Factorization.mul prime_15013 (Factorization.mul prime_144291899 Factorization.one))))) (by decide)

theorem state_360 : Certified 1956182816237858210 13693279706629188779 :=
  jump_cert (n := 1956182816237858209) (x := 13693279706629188840) state_359 (by decide) (by decide) (by decide)

theorem prime_2633 : Nat.Prime 2633 := by norm_num

theorem prime_8081 : Nat.Prime 8081 := by
  apply lucas_primality 8081 (3 : ZMod 8081)
  · change (3 : ZMod 8081)^8080 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8081-1) [2, 2, 2, 2, 5, 101] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_101 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 101 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 8081)^4040 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8081)^1616 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8081)^80 ≠ 1
      reduce_mod_char; decide


theorem prime_43731434524177 : Nat.Prime 43731434524177 := by
  apply lucas_primality 43731434524177 (15 : ZMod 43731434524177)
  · change (15 : ZMod 43731434524177)^43731434524176 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (43731434524177-1) [2, 2, 2, 2, 3, 3, 7, 2039, 2633, 8081] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_2039 (Factorization.mul prime_2633 (Factorization.mul prime_8081 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 2039 ∨ q = 2633 ∨ q = 8081 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (15 : ZMod 43731434524177)^21865717262088 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 43731434524177)^14577144841392 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 43731434524177)^6247347789168 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 43731434524177)^21447491184 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 43731434524177)^16608976272 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 43731434524177)^5411636496 ≠ 1
      reduce_mod_char; decide


theorem prime_571 : Nat.Prime 571 := by norm_num

theorem state_361 : Certified 1956182816237858211 13693279706629188778 :=
  skip_cert (n := 1956182816237858210) (x := 13693279706629188779) (t := 1) state_360 (by decide) (by decide) (Factorization.mul prime_41 (Factorization.mul prime_107 (Factorization.mul prime_571 (Factorization.mul prime_43731434524177 Factorization.one)))) (by decide)

theorem state_362 : Certified 1956182816237858212 13693279706629188671 :=
  jump_cert (n := 1956182816237858211) (x := 13693279706629188778) state_361 (by decide) (by decide) (by decide)

theorem prime_41801 : Nat.Prime 41801 := by
  apply lucas_primality 41801 (3 : ZMod 41801)
  · change (3 : ZMod 41801)^41800 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (41801-1) [2, 2, 2, 5, 5, 11, 19] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_19 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 19 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 41801)^20900 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41801)^8360 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41801)^3800 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41801)^2200 ≠ 1
      reduce_mod_char; decide


theorem prime_8893 : Nat.Prime 8893 := by
  apply lucas_primality 8893 (5 : ZMod 8893)
  · change (5 : ZMod 8893)^8892 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8893-1) [2, 2, 3, 3, 13, 19] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_19 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 19 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 8893)^4446 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 8893)^2964 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 8893)^684 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 8893)^468 ≠ 1
      reduce_mod_char; decide


theorem prime_1120519 : Nat.Prime 1120519 := by
  apply lucas_primality 1120519 (3 : ZMod 1120519)
  · change (3 : ZMod 1120519)^1120518 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1120519-1) [2, 3, 3, 7, 8893] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_8893 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 8893 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 1120519)^560259 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1120519)^373506 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1120519)^160074 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1120519)^126 ≠ 1
      reduce_mod_char; decide


theorem prime_466233561712927 : Nat.Prime 466233561712927 := by
  apply lucas_primality 466233561712927 (3 : ZMod 466233561712927)
  · change (3 : ZMod 466233561712927)^466233561712926 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (466233561712927-1) [2, 3, 3, 7, 79, 41801, 1120519] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_79 (Factorization.mul prime_41801 (Factorization.mul prime_1120519 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 79 ∨ q = 41801 ∨ q = 1120519 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 466233561712927)^233116780856463 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 466233561712927)^155411187237642 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 466233561712927)^66604794530418 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 466233561712927)^5901690654594 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 466233561712927)^11153646126 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 466233561712927)^416087154 ≠ 1
      reduce_mod_char; decide


theorem prime_410285534307375761 : Nat.Prime 410285534307375761 := by
  apply lucas_primality 410285534307375761 (3 : ZMod 410285534307375761)
  · change (3 : ZMod 410285534307375761)^410285534307375760 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (410285534307375761-1) [2, 2, 2, 2, 5, 11, 466233561712927] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_466233561712927 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 466233561712927 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 410285534307375761)^205142767153687880 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 410285534307375761)^82057106861475152 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 410285534307375761)^37298684937034160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 410285534307375761)^880 ≠ 1
      reduce_mod_char; decide


theorem state_363 : Certified 1956182816237858214 13693279706629188669 :=
  skip_cert (n := 1956182816237858212) (x := 13693279706629188671) (t := 2) state_362 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_89 (Factorization.mul prime_410285534307375761 Factorization.one))) (by decide)

theorem state_364 : Certified 1956182816237858215 13693279706629188666 :=
  jump_cert (n := 1956182816237858214) (x := 13693279706629188669) state_363 (by decide) (by decide) (by decide)

theorem state_365 : Certified 1956182816237858216 13693279706629188655 :=
  jump_cert (n := 1956182816237858215) (x := 13693279706629188666) state_364 (by decide) (by decide) (by decide)

theorem prime_1613 : Nat.Prime 1613 := by norm_num

theorem prime_9679 : Nat.Prime 9679 := by
  apply lucas_primality 9679 (3 : ZMod 9679)
  · change (3 : ZMod 9679)^9678 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9679-1) [2, 3, 1613] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1613 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1613 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 9679)^4839 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9679)^3226 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9679)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_5807401 : Nat.Prime 5807401 := by
  apply lucas_primality 5807401 (7 : ZMod 5807401)
  · change (7 : ZMod 5807401)^5807400 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5807401-1) [2, 2, 2, 3, 5, 5, 9679] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_9679 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 9679 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 5807401)^2903700 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 5807401)^1935800 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 5807401)^1161480 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 5807401)^600 ≠ 1
      reduce_mod_char; decide


theorem prime_2749 : Nat.Prime 2749 := by norm_num

theorem prime_51613 : Nat.Prime 51613 := by
  apply lucas_primality 51613 (2 : ZMod 51613)
  · change (2 : ZMod 51613)^51612 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (51613-1) [2, 2, 3, 11, 17, 23] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_17 (Factorization.mul prime_23 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 17 ∨ q = 23 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 51613)^25806 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 51613)^17204 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 51613)^4692 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 51613)^3036 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 51613)^2244 ≠ 1
      reduce_mod_char; decide


theorem prime_698637490589 : Nat.Prime 698637490589 := by
  apply lucas_primality 698637490589 (2 : ZMod 698637490589)
  · change (2 : ZMod 698637490589)^698637490588 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (698637490589-1) [2, 2, 1231, 2749, 51613] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1231 (Factorization.mul prime_2749 (Factorization.mul prime_51613 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1231 ∨ q = 2749 ∨ q = 51613 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 698637490589)^349318745294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 698637490589)^567536548 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 698637490589)^254142412 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 698637490589)^13536076 ≠ 1
      reduce_mod_char; decide


theorem state_366 : Certified 1956182816237858217 13693279706629188654 :=
  skip_cert (n := 1956182816237858216) (x := 13693279706629188655) (t := 1) state_365 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5807401 (Factorization.mul prime_698637490589 Factorization.one))))) (by decide)

theorem state_367 : Certified 1956182816237858218 13693279706629188651 :=
  jump_cert (n := 1956182816237858217) (x := 13693279706629188654) state_366 (by decide) (by decide) (by decide)

theorem prime_51241 : Nat.Prime 51241 := by
  apply lucas_primality 51241 (17 : ZMod 51241)
  · change (17 : ZMod 51241)^51240 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (51241-1) [2, 2, 2, 3, 5, 7, 61] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_61 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 61 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (17 : ZMod 51241)^25620 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 51241)^17080 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 51241)^10248 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 51241)^7320 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 51241)^840 ≠ 1
      reduce_mod_char; decide


theorem prime_7583669 : Nat.Prime 7583669 := by
  apply lucas_primality 7583669 (2 : ZMod 7583669)
  · change (2 : ZMod 7583669)^7583668 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7583669-1) [2, 2, 37, 51241] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_37 (Factorization.mul prime_51241 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 37 ∨ q = 51241 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 7583669)^3791834 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7583669)^204964 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7583669)^148 ≠ 1
      reduce_mod_char; decide


theorem prime_38585707873 : Nat.Prime 38585707873 := by
  apply lucas_primality 38585707873 (5 : ZMod 38585707873)
  · change (5 : ZMod 38585707873)^38585707872 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (38585707873-1) [2, 2, 2, 2, 2, 3, 53, 7583669] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_53 (Factorization.mul prime_7583669 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 53 ∨ q = 7583669 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 38585707873)^19292853936 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 38585707873)^12861902624 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 38585707873)^728032224 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 38585707873)^5088 ≠ 1
      reduce_mod_char; decide


theorem prime_5817953033090941 : Nat.Prime 5817953033090941 := by
  apply lucas_primality 5817953033090941 (11 : ZMod 5817953033090941)
  · change (11 : ZMod 5817953033090941)^5817953033090940 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5817953033090941-1) [2, 2, 3, 5, 7, 359, 38585707873] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_359 (Factorization.mul prime_38585707873 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 359 ∨ q = 38585707873 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 5817953033090941)^2908976516545470 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 5817953033090941)^1939317677696980 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 5817953033090941)^1163590606618188 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 5817953033090941)^831136147584420 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 5817953033090941)^16205997306660 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 5817953033090941)^150780 ≠ 1
      reduce_mod_char; decide


theorem prime_991 : Nat.Prime 991 := by norm_num

theorem state_368 : Certified 1956182816237858223 13693279706629188646 :=
  skip_cert (n := 1956182816237858218) (x := 13693279706629188651) (t := 5) state_367 (by decide) (by decide) (Factorization.mul prime_19 (Factorization.mul prime_991 (Factorization.mul prime_5817953033090941 Factorization.one))) (by decide)

theorem state_369 : Certified 1956182816237858224 13693279706629188627 :=
  jump_cert (n := 1956182816237858223) (x := 13693279706629188646) state_368 (by decide) (by decide) (by decide)

theorem prime_7549 : Nat.Prime 7549 := by
  apply lucas_primality 7549 (2 : ZMod 7549)
  · change (2 : ZMod 7549)^7548 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7549-1) [2, 2, 3, 17, 37] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_37 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 37 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 7549)^3774 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7549)^2516 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7549)^444 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7549)^204 ≠ 1
      reduce_mod_char; decide


theorem prime_56923 : Nat.Prime 56923 := by
  apply lucas_primality 56923 (3 : ZMod 56923)
  · change (3 : ZMod 56923)^56922 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (56923-1) [2, 3, 53, 179] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_53 (Factorization.mul prime_179 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 53 ∨ q = 179 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 56923)^28461 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56923)^18974 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56923)^1074 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56923)^318 ≠ 1
      reduce_mod_char; decide


theorem prime_227693 : Nat.Prime 227693 := by
  apply lucas_primality 227693 (2 : ZMod 227693)
  · change (2 : ZMod 227693)^227692 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (227693-1) [2, 2, 56923] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_56923 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 56923 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 227693)^113846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 227693)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_2803 : Nat.Prime 2803 := by norm_num

theorem prime_269089 : Nat.Prime 269089 := by
  apply lucas_primality 269089 (13 : ZMod 269089)
  · change (13 : ZMod 269089)^269088 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (269089-1) [2, 2, 2, 2, 2, 3, 2803] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2803 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2803 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (13 : ZMod 269089)^134544 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 269089)^89696 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 269089)^96 ≠ 1
      reduce_mod_char; decide


theorem prime_14530807 : Nat.Prime 14530807 := by
  apply lucas_primality 14530807 (3 : ZMod 14530807)
  · change (3 : ZMod 14530807)^14530806 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14530807-1) [2, 3, 3, 3, 269089] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_269089 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 269089 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 14530807)^7265403 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 14530807)^4843602 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 14530807)^54 ≠ 1
      reduce_mod_char; decide


theorem prime_14511357485768887 : Nat.Prime 14511357485768887 := by
  apply lucas_primality 14511357485768887 (5 : ZMod 14511357485768887)
  · change (5 : ZMod 14511357485768887)^14511357485768886 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14511357485768887-1) [2, 3, 17, 43, 227693, 14530807] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_43 (Factorization.mul prime_227693 (Factorization.mul prime_14530807 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 43 ∨ q = 227693 ∨ q = 14530807 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 14511357485768887)^7255678742884443 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 14511357485768887)^4837119161922962 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 14511357485768887)^853609263868758 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 14511357485768887)^337473429901602 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 14511357485768887)^63732119502 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 14511357485768887)^998661498 ≠ 1
      reduce_mod_char; decide


theorem state_370 : Certified 1956182816237861059 13693279706629185792 :=
  skip_cert (n := 1956182816237858224) (x := 13693279706629188627) (t := 2835) state_369 (by decide) (by decide) (Factorization.mul prime_7549 (Factorization.mul prime_14511357485768887 Factorization.one)) (by decide)

theorem state_371 : Certified 1956182816237861060 13693279706629178243 :=
  jump_cert (n := 1956182816237861059) (x := 13693279706629185792) state_370 (by decide) (by decide) (by decide)

theorem prime_1889 : Nat.Prime 1889 := by norm_num

theorem prime_9479003 : Nat.Prime 9479003 := by
  apply lucas_primality 9479003 (2 : ZMod 9479003)
  · change (2 : ZMod 9479003)^9479002 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9479003-1) [2, 13, 193, 1889] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_193 (Factorization.mul prime_1889 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 193 ∨ q = 1889 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 9479003)^4739501 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9479003)^729154 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9479003)^49114 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9479003)^5018 ≠ 1
      reduce_mod_char; decide


theorem prime_56874019 : Nat.Prime 56874019 := by
  apply lucas_primality 56874019 (3 : ZMod 56874019)
  · change (3 : ZMod 56874019)^56874018 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (56874019-1) [2, 3, 9479003] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_9479003 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 9479003 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 56874019)^28437009 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56874019)^18958006 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56874019)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_1567 : Nat.Prime 1567 := by norm_num

theorem prime_15671 : Nat.Prime 15671 := by
  apply lucas_primality 15671 (13 : ZMod 15671)
  · change (13 : ZMod 15671)^15670 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15671-1) [2, 5, 1567] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_1567 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 1567 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (13 : ZMod 15671)^7835 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 15671)^3134 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 15671)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_21839 : Nat.Prime 21839 := by
  apply lucas_primality 21839 (11 : ZMod 21839)
  · change (11 : ZMod 21839)^21838 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21839-1) [2, 61, 179] := (Factorization.mul prime_2 (Factorization.mul prime_61 (Factorization.mul prime_179 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 61 ∨ q = 179 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (11 : ZMod 21839)^10919 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 21839)^358 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 21839)^122 ≠ 1
      reduce_mod_char; decide


theorem prime_1926120917533 : Nat.Prime 1926120917533 := by
  apply lucas_primality 1926120917533 (11 : ZMod 1926120917533)
  · change (11 : ZMod 1926120917533)^1926120917532 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1926120917533-1) [2, 2, 3, 7, 67, 15671, 21839] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_67 (Factorization.mul prime_15671 (Factorization.mul prime_21839 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 67 ∨ q = 15671 ∨ q = 21839 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 1926120917533)^963060458766 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1926120917533)^642040305844 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1926120917533)^275160131076 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1926120917533)^28748073396 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1926120917533)^122909892 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1926120917533)^88196388 ≠ 1
      reduce_mod_char; decide


theorem state_372 : Certified 1956182816247036459 13693279706620002844 :=
  skip_cert (n := 1956182816237861060) (x := 13693279706629178243) (t := 9175399) state_371 (by decide) (by decide) (Factorization.mul prime_56874019 (Factorization.mul prime_1926120917533 Factorization.one)) (by decide)

theorem state_373 : Certified 1956182816247036460 13693279706563128825 :=
  jump_cert (n := 1956182816247036459) (x := 13693279706620002844) state_372 (by decide) (by decide) (by decide)

theorem prime_1181 : Nat.Prime 1181 := by norm_num

theorem prime_1136123 : Nat.Prime 1136123 := by
  apply lucas_primality 1136123 (2 : ZMod 1136123)
  · change (2 : ZMod 1136123)^1136122 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1136123-1) [2, 13, 37, 1181] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_37 (Factorization.mul prime_1181 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 37 ∨ q = 1181 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1136123)^568061 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1136123)^87394 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1136123)^30706 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1136123)^962 ≠ 1
      reduce_mod_char; decide


theorem prime_1361 : Nat.Prime 1361 := by norm_num

theorem prime_1154129 : Nat.Prime 1154129 := by
  apply lucas_primality 1154129 (3 : ZMod 1154129)
  · change (3 : ZMod 1154129)^1154128 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1154129-1) [2, 2, 2, 2, 53, 1361] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_53 (Factorization.mul prime_1361 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 53 ∨ q = 1361 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 1154129)^577064 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1154129)^21776 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1154129)^848 ≠ 1
      reduce_mod_char; decide


theorem prime_830972881 : Nat.Prime 830972881 := by
  apply lucas_primality 830972881 (11 : ZMod 830972881)
  · change (11 : ZMod 830972881)^830972880 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (830972881-1) [2, 2, 2, 2, 3, 3, 5, 1154129] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_1154129 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 1154129 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 830972881)^415486440 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 830972881)^276990960 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 830972881)^166194576 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 830972881)^720 ≠ 1
      reduce_mod_char; decide


theorem prime_413824494739 : Nat.Prime 413824494739 := by
  apply lucas_primality 413824494739 (2 : ZMod 413824494739)
  · change (2 : ZMod 413824494739)^413824494738 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (413824494739-1) [2, 3, 83, 830972881] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_83 (Factorization.mul prime_830972881 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 83 ∨ q = 830972881 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 413824494739)^206912247369 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 413824494739)^137941498246 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 413824494739)^4985837286 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 413824494739)^498 ≠ 1
      reduce_mod_char; decide


theorem state_374 : Certified 1956182816247036626 13693279706563128659 :=
  skip_cert (n := 1956182816247036460) (x := 13693279706563128825) (t := 166) state_373 (by decide) (by decide) (Factorization.mul prime_233 (Factorization.mul prime_1136123 (Factorization.mul prime_413824494739 Factorization.one))) (by decide)

theorem state_375 : Certified 1956182816247036627 13693279706563128426 :=
  jump_cert (n := 1956182816247036626) (x := 13693279706563128659) state_374 (by decide) (by decide) (by decide)

theorem state_376 : Certified 1956182816247036628 13693279706563128399 :=
  jump_cert (n := 1956182816247036627) (x := 13693279706563128426) state_375 (by decide) (by decide) (by decide)

theorem prime_29389 : Nat.Prime 29389 := by
  apply lucas_primality 29389 (2 : ZMod 29389)
  · change (2 : ZMod 29389)^29388 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (29389-1) [2, 2, 3, 31, 79] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_79 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 79 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 29389)^14694 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29389)^9796 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29389)^948 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29389)^372 ≠ 1
      reduce_mod_char; decide


theorem prime_6700693 : Nat.Prime 6700693 := by
  apply lucas_primality 6700693 (2 : ZMod 6700693)
  · change (2 : ZMod 6700693)^6700692 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6700693-1) [2, 2, 3, 19, 29389] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_29389 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 29389 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 6700693)^3350346 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6700693)^2233564 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6700693)^352668 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6700693)^228 ≠ 1
      reduce_mod_char; decide


theorem prime_13696216493 : Nat.Prime 13696216493 := by
  apply lucas_primality 13696216493 (2 : ZMod 13696216493)
  · change (2 : ZMod 13696216493)^13696216492 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13696216493-1) [2, 2, 7, 73, 6700693] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_73 (Factorization.mul prime_6700693 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 73 ∨ q = 6700693 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 13696216493)^6848108246 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13696216493)^1956602356 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13696216493)^187619404 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13696216493)^2044 ≠ 1
      reduce_mod_char; decide


theorem prime_174749 : Nat.Prime 174749 := by
  apply lucas_primality 174749 (3 : ZMod 174749)
  · change (3 : ZMod 174749)^174748 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (174749-1) [2, 2, 7, 79, 79] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_79 (Factorization.mul prime_79 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 79 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 174749)^87374 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 174749)^24964 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 174749)^2212 ≠ 1
      reduce_mod_char; decide


theorem prime_349499 : Nat.Prime 349499 := by
  apply lucas_primality 349499 (2 : ZMod 349499)
  · change (2 : ZMod 349499)^349498 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (349499-1) [2, 174749] := (Factorization.mul prime_2 (Factorization.mul prime_174749 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 174749 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 349499)^174749 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 349499)^2 ≠ 1
      reduce_mod_char; decide


theorem state_377 : Certified 1956182816247036632 13693279706563128395 :=
  skip_cert (n := 1956182816247036628) (x := 13693279706563128399) (t := 4) state_376 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_23 (Factorization.mul prime_199 (Factorization.mul prime_349499 (Factorization.mul prime_13696216493 Factorization.one))))) (by decide)

theorem state_378 : Certified 1956182816247036633 13693279706563128390 :=
  jump_cert (n := 1956182816247036632) (x := 13693279706563128395) state_377 (by decide) (by decide) (by decide)

theorem state_379 : Certified 1956182816247036634 13693279706563128387 :=
  jump_cert (n := 1956182816247036633) (x := 13693279706563128390) state_378 (by decide) (by decide) (by decide)

theorem prime_677 : Nat.Prime 677 := by norm_num

theorem prime_5417 : Nat.Prime 5417 := by
  apply lucas_primality 5417 (3 : ZMod 5417)
  · change (3 : ZMod 5417)^5416 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5417-1) [2, 2, 2, 677] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_677 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 677 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 5417)^2708 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5417)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_885713 : Nat.Prime 885713 := by
  apply lucas_primality 885713 (3 : ZMod 885713)
  · change (3 : ZMod 885713)^885712 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (885713-1) [2, 2, 2, 2, 197, 281] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_197 (Factorization.mul prime_281 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 197 ∨ q = 281 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 885713)^442856 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 885713)^4496 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 885713)^3152 ≠ 1
      reduce_mod_char; decide


theorem prime_1133712641 : Nat.Prime 1133712641 := by
  apply lucas_primality 1133712641 (6 : ZMod 1133712641)
  · change (6 : ZMod 1133712641)^1133712640 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1133712641-1) [2, 2, 2, 2, 2, 2, 2, 2, 5, 885713] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_885713 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 885713 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 1133712641)^566856320 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 1133712641)^226742528 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 1133712641)^1280 ≠ 1
      reduce_mod_char; decide


theorem prime_1142782342129 : Nat.Prime 1142782342129 := by
  apply lucas_primality 1142782342129 (11 : ZMod 1142782342129)
  · change (11 : ZMod 1142782342129)^1142782342128 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1142782342129-1) [2, 2, 2, 2, 3, 3, 7, 1133712641] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_1133712641 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 1133712641 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 1142782342129)^571391171064 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1142782342129)^380927447376 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1142782342129)^163254620304 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1142782342129)^1008 ≠ 1
      reduce_mod_char; decide


theorem prime_4571129368517 : Nat.Prime 4571129368517 := by
  apply lucas_primality 4571129368517 (2 : ZMod 4571129368517)
  · change (2 : ZMod 4571129368517)^4571129368516 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4571129368517-1) [2, 2, 1142782342129] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1142782342129 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1142782342129 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 4571129368517)^2285564684258 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4571129368517)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_20222676326319209 : Nat.Prime 20222676326319209 := by
  apply lucas_primality 20222676326319209 (6 : ZMod 20222676326319209)
  · change (6 : ZMod 20222676326319209)^20222676326319208 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20222676326319209-1) [2, 2, 2, 7, 79, 4571129368517] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_79 (Factorization.mul prime_4571129368517 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 79 ∨ q = 4571129368517 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 20222676326319209)^10111338163159604 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 20222676326319209)^2888953760902744 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 20222676326319209)^255983244636952 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 20222676326319209)^4424 ≠ 1
      reduce_mod_char; decide


theorem state_380 : Certified 1956182816247037258 13693279706563127763 :=
  skip_cert (n := 1956182816247036634) (x := 13693279706563128387) (t := 624) state_379 (by decide) (by decide) (Factorization.mul prime_5417 (Factorization.mul prime_20222676326319209 Factorization.one)) (by decide)

theorem state_381 : Certified 1956182816247037259 13693279706563122346 :=
  jump_cert (n := 1956182816247037258) (x := 13693279706563127763) state_380 (by decide) (by decide) (by decide)

theorem prime_57191 : Nat.Prime 57191 := by
  apply lucas_primality 57191 (7 : ZMod 57191)
  · change (7 : ZMod 57191)^57190 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (57191-1) [2, 5, 7, 19, 43] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_19 (Factorization.mul prime_43 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 43 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 57191)^28595 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 57191)^11438 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 57191)^8170 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 57191)^3010 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 57191)^1330 ≠ 1
      reduce_mod_char; decide


theorem prime_1638979679 : Nat.Prime 1638979679 := by
  apply lucas_primality 1638979679 (14 : ZMod 1638979679)
  · change (14 : ZMod 1638979679)^1638979678 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1638979679-1) [2, 7, 23, 89, 57191] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_23 (Factorization.mul prime_89 (Factorization.mul prime_57191 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 23 ∨ q = 89 ∨ q = 57191 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 1638979679)^819489839 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1638979679)^234139954 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1638979679)^71259986 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1638979679)^18415502 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 1638979679)^28658 ≠ 1
      reduce_mod_char; decide


theorem prime_27471463 : Nat.Prime 27471463 := by
  apply lucas_primality 27471463 (5 : ZMod 27471463)
  · change (5 : ZMod 27471463)^27471462 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (27471463-1) [2, 3, 59, 71, 1093] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_59 (Factorization.mul prime_71 (Factorization.mul prime_1093 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 59 ∨ q = 71 ∨ q = 1093 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 27471463)^13735731 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 27471463)^9157154 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 27471463)^465618 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 27471463)^386922 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 27471463)^25134 ≠ 1
      reduce_mod_char; decide


theorem state_382 : Certified 1956182816247037260 13693279706563122345 :=
  skip_cert (n := 1956182816247037259) (x := 13693279706563122346) (t := 1) state_381 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_811 (Factorization.mul prime_27471463 (Factorization.mul prime_1638979679 Factorization.one)))) (by decide)

theorem state_383 : Certified 1956182816247037261 13693279706563122342 :=
  jump_cert (n := 1956182816247037260) (x := 13693279706563122345) state_382 (by decide) (by decide) (by decide)

theorem prime_1549 : Nat.Prime 1549 := by norm_num

theorem prime_494093 : Nat.Prime 494093 := by
  apply lucas_primality 494093 (2 : ZMod 494093)
  · change (2 : ZMod 494093)^494092 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (494093-1) [2, 2, 101, 1223] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_101 (Factorization.mul prime_1223 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 101 ∨ q = 1223 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 494093)^247046 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 494093)^4892 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 494093)^404 ≠ 1
      reduce_mod_char; decide


theorem prime_653 : Nat.Prime 653 := by norm_num

theorem prime_7085051 : Nat.Prime 7085051 := by
  apply lucas_primality 7085051 (2 : ZMod 7085051)
  · change (2 : ZMod 7085051)^7085050 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7085051-1) [2, 5, 5, 7, 31, 653] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_31 (Factorization.mul prime_653 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 31 ∨ q = 653 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 7085051)^3542525 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7085051)^1417010 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7085051)^1012150 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7085051)^228550 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7085051)^10850 ≠ 1
      reduce_mod_char; decide


theorem prime_8426633666128547479 : Nat.Prime 8426633666128547479 := by
  apply lucas_primality 8426633666128547479 (3 : ZMod 8426633666128547479)
  · change (3 : ZMod 8426633666128547479)^8426633666128547478 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8426633666128547479-1) [2, 3, 7, 37, 1549, 494093, 7085051] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_37 (Factorization.mul prime_1549 (Factorization.mul prime_494093 (Factorization.mul prime_7085051 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 37 ∨ q = 1549 ∨ q = 494093 ∨ q = 7085051 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 8426633666128547479)^4213316833064273739 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8426633666128547479)^2808877888709515826 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8426633666128547479)^1203804809446935354 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8426633666128547479)^227746855841312094 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8426633666128547479)^5440047557216622 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8426633666128547479)^17054752174446 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8426633666128547479)^1189353988578 ≠ 1
      reduce_mod_char; decide


theorem state_384 : Certified 1956182816247037262 13693279706563122341 :=
  skip_cert (n := 1956182816247037261) (x := 13693279706563122342) (t := 1) state_383 (by decide) (by decide) (Factorization.mul prime_13 (Factorization.mul prime_8426633666128547479 Factorization.one)) (by decide)

theorem state_385 : Certified 1956182816247037263 13693279706563122328 :=
  jump_cert (n := 1956182816247037262) (x := 13693279706563122341) state_384 (by decide) (by decide) (by decide)

theorem prime_821 : Nat.Prime 821 := by norm_num

theorem prime_611485727 : Nat.Prime 611485727 := by
  apply lucas_primality 611485727 (10 : ZMod 611485727)
  · change (10 : ZMod 611485727)^611485726 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (611485727-1) [2, 31, 41, 293, 821] := (Factorization.mul prime_2 (Factorization.mul prime_31 (Factorization.mul prime_41 (Factorization.mul prime_293 (Factorization.mul prime_821 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 31 ∨ q = 41 ∨ q = 293 ∨ q = 821 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 611485727)^305742863 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 611485727)^19725346 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 611485727)^14914286 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 611485727)^2086982 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 611485727)^744806 ≠ 1
      reduce_mod_char; decide


theorem prime_969435731501514311 : Nat.Prime 969435731501514311 := by
  apply lucas_primality 969435731501514311 (11 : ZMod 969435731501514311)
  · change (11 : ZMod 969435731501514311)^969435731501514310 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (969435731501514311-1) [2, 5, 11, 79, 241, 757, 611485727] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_79 (Factorization.mul prime_241 (Factorization.mul prime_757 (Factorization.mul prime_611485727 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 79 ∨ q = 241 ∨ q = 757 ∨ q = 611485727 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 969435731501514311)^484717865750757155 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 969435731501514311)^193887146300302862 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 969435731501514311)^88130521045592210 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 969435731501514311)^12271338373436890 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 969435731501514311)^4022554902495910 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 969435731501514311)^1280628443198830 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 969435731501514311)^1585377530 ≠ 1
      reduce_mod_char; decide


theorem state_386 : Certified 1956182816247037319 13693279706563122272 :=
  skip_cert (n := 1956182816247037263) (x := 13693279706563122328) (t := 56) state_385 (by decide) (by decide) (Factorization.mul prime_113 (Factorization.mul prime_969435731501514311 Factorization.one)) (by decide)

theorem state_387 : Certified 1956182816247037320 13693279706563122159 :=
  jump_cert (n := 1956182816247037319) (x := 13693279706563122272) state_386 (by decide) (by decide) (by decide)

theorem state_388 : Certified 1956182816247037321 13693279706563122156 :=
  jump_cert (n := 1956182816247037320) (x := 13693279706563122159) state_387 (by decide) (by decide) (by decide)

theorem prime_787 : Nat.Prime 787 := by norm_num

theorem prime_2063 : Nat.Prime 2063 := by norm_num

theorem prime_21845633048497 : Nat.Prime 21845633048497 := by
  apply lucas_primality 21845633048497 (5 : ZMod 21845633048497)
  · change (5 : ZMod 21845633048497)^21845633048496 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21845633048497-1) [2, 2, 2, 2, 3, 3, 41, 43, 53, 787, 2063] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_41 (Factorization.mul prime_43 (Factorization.mul prime_53 (Factorization.mul prime_787 (Factorization.mul prime_2063 Factorization.one)))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 41 ∨ q = 43 ∨ q = 53 ∨ q = 787 ∨ q = 2063 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 21845633048497)^10922816524248 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21845633048497)^7281877682832 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21845633048497)^532820318256 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21845633048497)^508037977872 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21845633048497)^412181755632 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21845633048497)^27758110608 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 21845633048497)^10589254992 ≠ 1
      reduce_mod_char; decide


theorem prime_5477311882983555817 : Nat.Prime 5477311882983555817 := by
  apply lucas_primality 5477311882983555817 (5 : ZMod 5477311882983555817)
  · change (5 : ZMod 5477311882983555817)^5477311882983555816 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5477311882983555817-1) [2, 2, 2, 3, 31, 337, 21845633048497] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_337 (Factorization.mul prime_21845633048497 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 337 ∨ q = 21845633048497 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 5477311882983555817)^2738655941491777908 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5477311882983555817)^1825770627661185272 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5477311882983555817)^176687480096243736 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5477311882983555817)^16253150988081768 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5477311882983555817)^250728 ≠ 1
      reduce_mod_char; decide


theorem prime_21909247531934223269 : Nat.Prime 21909247531934223269 := by
  apply lucas_primality 21909247531934223269 (2 : ZMod 21909247531934223269)
  · change (2 : ZMod 21909247531934223269)^21909247531934223268 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21909247531934223269-1) [2, 2, 5477311882983555817] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5477311882983555817 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5477311882983555817 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 21909247531934223269)^10954623765967111634 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21909247531934223269)^4 ≠ 1
      reduce_mod_char; decide


theorem state_389 : Certified 1956182816247037322 13693279706563122155 :=
  skip_cert (n := 1956182816247037321) (x := 13693279706563122156) (t := 1) state_388 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_21909247531934223269 Factorization.one)) (by decide)

theorem state_390 : Certified 1956182816247037323 13693279706563122150 :=
  jump_cert (n := 1956182816247037322) (x := 13693279706563122155) state_389 (by decide) (by decide) (by decide)

theorem state_391 : Certified 1956182816247037324 13693279706563122147 :=
  jump_cert (n := 1956182816247037323) (x := 13693279706563122150) state_390 (by decide) (by decide) (by decide)

theorem prime_10111 : Nat.Prime 10111 := by
  apply lucas_primality 10111 (12 : ZMod 10111)
  · change (12 : ZMod 10111)^10110 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10111-1) [2, 3, 5, 337] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_337 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 337 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (12 : ZMod 10111)^5055 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 10111)^3370 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 10111)^2022 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 10111)^30 ≠ 1
      reduce_mod_char; decide


theorem prime_2269 : Nat.Prime 2269 := by norm_num

theorem prime_12729091 : Nat.Prime 12729091 := by
  apply lucas_primality 12729091 (2 : ZMod 12729091)
  · change (2 : ZMod 12729091)^12729090 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12729091-1) [2, 3, 5, 11, 17, 2269] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_17 (Factorization.mul prime_2269 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 2269 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 12729091)^6364545 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12729091)^4243030 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12729091)^2545818 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12729091)^1157190 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12729091)^748770 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12729091)^5610 ≠ 1
      reduce_mod_char; decide


theorem prime_6720960049 : Nat.Prime 6720960049 := by
  apply lucas_primality 6720960049 (7 : ZMod 6720960049)
  · change (7 : ZMod 6720960049)^6720960048 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6720960049-1) [2, 2, 2, 2, 3, 11, 12729091] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_12729091 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 12729091 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 6720960049)^3360480024 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6720960049)^2240320016 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6720960049)^610996368 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 6720960049)^528 ≠ 1
      reduce_mod_char; decide


theorem prime_15901616730972727 : Nat.Prime 15901616730972727 := by
  apply lucas_primality 15901616730972727 (5 : ZMod 15901616730972727)
  · change (5 : ZMod 15901616730972727)^15901616730972726 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15901616730972727-1) [2, 3, 3, 13, 10111, 6720960049] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_10111 (Factorization.mul prime_6720960049 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 10111 ∨ q = 6720960049 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 15901616730972727)^7950808365486363 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15901616730972727)^5300538910324242 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15901616730972727)^1223201286997902 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15901616730972727)^1572704651466 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15901616730972727)^2365974 ≠ 1
      reduce_mod_char; decide


theorem state_392 : Certified 1956182816247037359 13693279706563122112 :=
  skip_cert (n := 1956182816247037324) (x := 13693279706563122147) (t := 35) state_391 (by decide) (by decide) (Factorization.mul prime_83 (Factorization.mul prime_83 (Factorization.mul prime_15901616730972727 Factorization.one))) (by decide)

theorem state_393 : Certified 1956182816247037360 13693279706563122029 :=
  jump_cert (n := 1956182816247037359) (x := 13693279706563122112) state_392 (by decide) (by decide) (by decide)

theorem prime_2417 : Nat.Prime 2417 := by norm_num

theorem prime_3041 : Nat.Prime 3041 := by norm_num

theorem prime_1021777 : Nat.Prime 1021777 := by
  apply lucas_primality 1021777 (10 : ZMod 1021777)
  · change (10 : ZMod 1021777)^1021776 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1021777-1) [2, 2, 2, 2, 3, 7, 3041] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_3041 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 3041 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 1021777)^510888 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1021777)^340592 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1021777)^145968 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1021777)^336 ≠ 1
      reduce_mod_char; decide


theorem prime_24430688071 : Nat.Prime 24430688071 := by
  apply lucas_primality 24430688071 (3 : ZMod 24430688071)
  · change (3 : ZMod 24430688071)^24430688070 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (24430688071-1) [2, 3, 5, 797, 1021777] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_797 (Factorization.mul prime_1021777 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 797 ∨ q = 1021777 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 24430688071)^12215344035 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 24430688071)^8143562690 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 24430688071)^4886137614 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 24430688071)^30653310 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 24430688071)^23910 ≠ 1
      reduce_mod_char; decide


theorem prime_472391784540857 : Nat.Prime 472391784540857 := by
  apply lucas_primality 472391784540857 (3 : ZMod 472391784540857)
  · change (3 : ZMod 472391784540857)^472391784540856 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (472391784540857-1) [2, 2, 2, 2417, 24430688071] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2417 (Factorization.mul prime_24430688071 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2417 ∨ q = 24430688071 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 472391784540857)^236195892270428 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 472391784540857)^195445504568 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 472391784540857)^19336 ≠ 1
      reduce_mod_char; decide


theorem prime_4547 : Nat.Prime 4547 := by norm_num

theorem state_394 : Certified 1956182816247037362 13693279706563122027 :=
  skip_cert (n := 1956182816247037360) (x := 13693279706563122029) (t := 2) state_393 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_4547 (Factorization.mul prime_472391784540857 Factorization.one)))) (by decide)

theorem state_395 : Certified 1956182816247037363 13693279706563122024 :=
  jump_cert (n := 1956182816247037362) (x := 13693279706563122027) state_394 (by decide) (by decide) (by decide)

theorem prime_44059 : Nat.Prime 44059 := by
  apply lucas_primality 44059 (2 : ZMod 44059)
  · change (2 : ZMod 44059)^44058 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (44059-1) [2, 3, 7, 1049] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_1049 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 1049 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 44059)^22029 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 44059)^14686 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 44059)^6294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 44059)^42 ≠ 1
      reduce_mod_char; decide


theorem prime_1193 : Nat.Prime 1193 := by norm_num

theorem prime_1733 : Nat.Prime 1733 := by norm_num

theorem prime_211427 : Nat.Prime 211427 := by
  apply lucas_primality 211427 (2 : ZMod 211427)
  · change (2 : ZMod 211427)^211426 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (211427-1) [2, 61, 1733] := (Factorization.mul prime_2 (Factorization.mul prime_61 (Factorization.mul prime_1733 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 61 ∨ q = 1733 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 211427)^105713 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 211427)^3466 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 211427)^122 ≠ 1
      reduce_mod_char; decide


theorem prime_26172139430183 : Nat.Prime 26172139430183 := by
  apply lucas_primality 26172139430183 (5 : ZMod 26172139430183)
  · change (5 : ZMod 26172139430183)^26172139430182 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (26172139430183-1) [2, 29, 1193, 1789, 211427] := (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_1193 (Factorization.mul prime_1789 (Factorization.mul prime_211427 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 1193 ∨ q = 1789 ∨ q = 211427 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 26172139430183)^13086069715091 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 26172139430183)^902487566558 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 26172139430183)^21938088374 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 26172139430183)^14629479838 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 26172139430183)^123788066 ≠ 1
      reduce_mod_char; decide


theorem state_396 : Certified 1956182816247037367 13693279706563122020 :=
  skip_cert (n := 1956182816247037363) (x := 13693279706563122024) (t := 4) state_395 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_19 (Factorization.mul prime_44059 (Factorization.mul prime_26172139430183 Factorization.one)))) (by decide)

theorem state_397 : Certified 1956182816247037368 13693279706563122015 :=
  jump_cert (n := 1956182816247037367) (x := 13693279706563122020) state_396 (by decide) (by decide) (by decide)

theorem state_398 : Certified 1956182816247037369 13693279706563122012 :=
  jump_cert (n := 1956182816247037368) (x := 13693279706563122015) state_397 (by decide) (by decide) (by decide)

theorem prime_4177 : Nat.Prime 4177 := by norm_num

theorem prime_154958347 : Nat.Prime 154958347 := by
  apply lucas_primality 154958347 (2 : ZMod 154958347)
  · change (2 : ZMod 154958347)^154958346 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (154958347-1) [2, 3, 3, 3, 3, 229, 4177] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_229 (Factorization.mul prime_4177 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 229 ∨ q = 4177 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 154958347)^77479173 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 154958347)^51652782 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 154958347)^676674 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 154958347)^37098 ≠ 1
      reduce_mod_char; decide


theorem prime_2381 : Nat.Prime 2381 := by norm_num

theorem prime_41203 : Nat.Prime 41203 := by
  apply lucas_primality 41203 (3 : ZMod 41203)
  · change (3 : ZMod 41203)^41202 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (41203-1) [2, 3, 3, 3, 7, 109] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_109 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 41203)^20601 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41203)^13734 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41203)^5886 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41203)^378 ≠ 1
      reduce_mod_char; decide


theorem prime_706939895659 : Nat.Prime 706939895659 := by
  apply lucas_primality 706939895659 (2 : ZMod 706939895659)
  · change (2 : ZMod 706939895659)^706939895658 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (706939895659-1) [2, 3, 1201, 2381, 41203] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1201 (Factorization.mul prime_2381 (Factorization.mul prime_41203 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1201 ∨ q = 2381 ∨ q = 41203 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 706939895659)^353469947829 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 706939895659)^235646631886 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 706939895659)^588626058 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 706939895659)^296908818 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 706939895659)^17157486 ≠ 1
      reduce_mod_char; decide


theorem state_399 : Certified 1956182816339129384 13693279706471029997 :=
  skip_cert (n := 1956182816247037369) (x := 13693279706563122012) (t := 92092015) state_398 (by decide) (by decide) (Factorization.mul prime_154958347 (Factorization.mul prime_706939895659 Factorization.one)) (by decide)

theorem state_400 : Certified 1956182816339129385 13693279706316071650 :=
  jump_cert (n := 1956182816339129384) (x := 13693279706471029997) state_399 (by decide) (by decide) (by decide)

theorem prime_11503 : Nat.Prime 11503 := by
  apply lucas_primality 11503 (3 : ZMod 11503)
  · change (3 : ZMod 11503)^11502 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11503-1) [2, 3, 3, 3, 3, 71] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_71 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 71 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 11503)^5751 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11503)^3834 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11503)^162 ≠ 1
      reduce_mod_char; decide


theorem prime_102974857 : Nat.Prime 102974857 := by
  apply lucas_primality 102974857 (13 : ZMod 102974857)
  · change (13 : ZMod 102974857)^102974856 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (102974857-1) [2, 2, 2, 3, 373, 11503] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_373 (Factorization.mul prime_11503 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 373 ∨ q = 11503 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (13 : ZMod 102974857)^51487428 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 102974857)^34324952 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 102974857)^276072 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 102974857)^8952 ≠ 1
      reduce_mod_char; decide


theorem prime_1647597713 : Nat.Prime 1647597713 := by
  apply lucas_primality 1647597713 (3 : ZMod 1647597713)
  · change (3 : ZMod 1647597713)^1647597712 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1647597713-1) [2, 2, 2, 2, 102974857] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_102974857 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 102974857 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 1647597713)^823798856 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1647597713)^16 ≠ 1
      reduce_mod_char; decide


theorem prime_494322151440539 : Nat.Prime 494322151440539 := by
  apply lucas_primality 494322151440539 (2 : ZMod 494322151440539)
  · change (2 : ZMod 494322151440539)^494322151440538 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (494322151440539-1) [2, 67, 2239, 1647597713] := (Factorization.mul prime_2 (Factorization.mul prime_67 (Factorization.mul prime_2239 (Factorization.mul prime_1647597713 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 67 ∨ q = 2239 ∨ q = 1647597713 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 494322151440539)^247161075720269 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 494322151440539)^7377942558814 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 494322151440539)^220778093542 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 494322151440539)^300026 ≠ 1
      reduce_mod_char; decide


theorem prime_1327 : Nat.Prime 1327 := by norm_num

theorem state_401 : Certified 1956182816339129504 13693279706316071531 :=
  skip_cert (n := 1956182816339129385) (x := 13693279706316071650) (t := 119) state_400 (by decide) (by decide) (Factorization.mul prime_167 (Factorization.mul prime_1327 (Factorization.mul prime_494322151440539 Factorization.one))) (by decide)

theorem state_402 : Certified 1956182816339129505 13693279706316071364 :=
  jump_cert (n := 1956182816339129504) (x := 13693279706316071531) state_401 (by decide) (by decide) (by decide)

theorem state_403 : Certified 1956182816339129506 13693279706316071361 :=
  jump_cert (n := 1956182816339129505) (x := 13693279706316071364) state_402 (by decide) (by decide) (by decide)

theorem prime_572321 : Nat.Prime 572321 := by
  apply lucas_primality 572321 (3 : ZMod 572321)
  · change (3 : ZMod 572321)^572320 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (572321-1) [2, 2, 2, 2, 2, 5, 7, 7, 73] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_73 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 73 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 572321)^286160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 572321)^114464 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 572321)^81760 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 572321)^7840 ≠ 1
      reduce_mod_char; decide


theorem prime_421 : Nat.Prime 421 := by norm_num

theorem prime_379 : Nat.Prime 379 := by norm_num

theorem prime_4606367 : Nat.Prime 4606367 := by
  apply lucas_primality 4606367 (5 : ZMod 4606367)
  · change (5 : ZMod 4606367)^4606366 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4606367-1) [2, 59, 103, 379] := (Factorization.mul prime_2 (Factorization.mul prime_59 (Factorization.mul prime_103 (Factorization.mul prime_379 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 59 ∨ q = 103 ∨ q = 379 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 4606367)^2303183 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4606367)^78074 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4606367)^44722 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4606367)^12154 ≠ 1
      reduce_mod_char; decide


theorem prime_162899562589 : Nat.Prime 162899562589 := by
  apply lucas_primality 162899562589 (2 : ZMod 162899562589)
  · change (2 : ZMod 162899562589)^162899562588 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (162899562589-1) [2, 2, 3, 7, 421, 4606367] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_421 (Factorization.mul prime_4606367 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 421 ∨ q = 4606367 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 162899562589)^81449781294 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 162899562589)^54299854196 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 162899562589)^23271366084 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 162899562589)^386934828 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 162899562589)^35364 ≠ 1
      reduce_mod_char; decide


theorem state_404 : Certified 1956182816339129507 13693279706316071360 :=
  skip_cert (n := 1956182816339129506) (x := 13693279706316071361) (t := 1) state_403 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_47 (Factorization.mul prime_572321 (Factorization.mul prime_162899562589 Factorization.one))))) (by decide)

theorem state_405 : Certified 1956182816339129508 13693279706316071355 :=
  jump_cert (n := 1956182816339129507) (x := 13693279706316071360) state_404 (by decide) (by decide) (by decide)

theorem state_406 : Certified 1956182816339129509 13693279706316071352 :=
  jump_cert (n := 1956182816339129508) (x := 13693279706316071355) state_405 (by decide) (by decide) (by decide)

theorem prime_970481 : Nat.Prime 970481 := by
  apply lucas_primality 970481 (3 : ZMod 970481)
  · change (3 : ZMod 970481)^970480 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (970481-1) [2, 2, 2, 2, 5, 7, 1733] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_1733 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 1733 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 970481)^485240 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 970481)^194096 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 970481)^138640 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 970481)^560 ≠ 1
      reduce_mod_char; decide


theorem prime_491063387 : Nat.Prime 491063387 := by
  apply lucas_primality 491063387 (6 : ZMod 491063387)
  · change (6 : ZMod 491063387)^491063386 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (491063387-1) [2, 11, 23, 970481] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_23 (Factorization.mul prime_970481 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 23 ∨ q = 970481 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 491063387)^245531693 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 491063387)^44642126 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 491063387)^21350582 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 491063387)^506 ≠ 1
      reduce_mod_char; decide


theorem prime_215085763507 : Nat.Prime 215085763507 := by
  apply lucas_primality 215085763507 (2 : ZMod 215085763507)
  · change (2 : ZMod 215085763507)^215085763506 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (215085763507-1) [2, 3, 73, 491063387] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_73 (Factorization.mul prime_491063387 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 73 ∨ q = 491063387 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 215085763507)^107542881753 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 215085763507)^71695254502 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 215085763507)^2946380322 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 215085763507)^438 ≠ 1
      reduce_mod_char; decide


theorem prime_20021 : Nat.Prime 20021 := by
  apply lucas_primality 20021 (3 : ZMod 20021)
  · change (3 : ZMod 20021)^20020 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20021-1) [2, 2, 5, 7, 11, 13] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_13 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 20021)^10010 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20021)^4004 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20021)^2860 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20021)^1820 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20021)^1540 ≠ 1
      reduce_mod_char; decide


theorem prime_25439 : Nat.Prime 25439 := by
  apply lucas_primality 25439 (7 : ZMod 25439)
  · change (7 : ZMod 25439)^25438 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (25439-1) [2, 7, 23, 79] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_23 (Factorization.mul prime_79 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 23 ∨ q = 79 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 25439)^12719 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 25439)^3634 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 25439)^1106 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 25439)^322 ≠ 1
      reduce_mod_char; decide


theorem state_407 : Certified 1956182816339149109 13693279706316051752 :=
  skip_cert (n := 1956182816339129509) (x := 13693279706316071352) (t := 19600) state_406 (by decide) (by decide) (Factorization.mul prime_20021 (Factorization.mul prime_25439 (Factorization.mul prime_215085763507 Factorization.one))) (by decide)

theorem state_408 : Certified 1956182816339149110 13693279706316031731 :=
  jump_cert (n := 1956182816339149109) (x := 13693279706316051752) state_407 (by decide) (by decide) (by decide)

theorem state_409 : Certified 1956182816339149111 13693279706316031728 :=
  jump_cert (n := 1956182816339149110) (x := 13693279706316031731) state_408 (by decide) (by decide) (by decide)

theorem prime_32569 : Nat.Prime 32569 := by
  apply lucas_primality 32569 (7 : ZMod 32569)
  · change (7 : ZMod 32569)^32568 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (32569-1) [2, 2, 2, 3, 23, 59] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_59 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 59 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 32569)^16284 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 32569)^10856 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 32569)^1416 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 32569)^552 ≠ 1
      reduce_mod_char; decide


theorem prime_38557 : Nat.Prime 38557 := by
  apply lucas_primality 38557 (2 : ZMod 38557)
  · change (2 : ZMod 38557)^38556 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (38557-1) [2, 2, 3, 3, 3, 3, 7, 17] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_17 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 17 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 38557)^19278 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 38557)^12852 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 38557)^5508 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 38557)^2268 ≠ 1
      reduce_mod_char; decide


theorem prime_1156711 : Nat.Prime 1156711 := by
  apply lucas_primality 1156711 (12 : ZMod 1156711)
  · change (12 : ZMod 1156711)^1156710 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1156711-1) [2, 3, 5, 38557] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_38557 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 38557 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (12 : ZMod 1156711)^578355 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 1156711)^385570 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 1156711)^231342 ≠ 1
      reduce_mod_char; decide
    · change (12 : ZMod 1156711)^30 ≠ 1
      reduce_mod_char; decide


theorem prime_2894090923 : Nat.Prime 2894090923 := by
  apply lucas_primality 2894090923 (2 : ZMod 2894090923)
  · change (2 : ZMod 2894090923)^2894090922 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2894090923-1) [2, 3, 3, 139, 1156711] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_139 (Factorization.mul prime_1156711 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 139 ∨ q = 1156711 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 2894090923)^1447045461 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2894090923)^964696974 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2894090923)^20820798 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2894090923)^2502 ≠ 1
      reduce_mod_char; decide


theorem prime_8624390950541 : Nat.Prime 8624390950541 := by
  apply lucas_primality 8624390950541 (2 : ZMod 8624390950541)
  · change (2 : ZMod 8624390950541)^8624390950540 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8624390950541-1) [2, 2, 5, 149, 2894090923] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_149 (Factorization.mul prime_2894090923 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 149 ∨ q = 2894090923 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 8624390950541)^4312195475270 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8624390950541)^1724878190108 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8624390950541)^57881818460 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8624390950541)^2980 ≠ 1
      reduce_mod_char; decide


theorem prime_3363512470710991 : Nat.Prime 3363512470710991 := by
  apply lucas_primality 3363512470710991 (3 : ZMod 3363512470710991)
  · change (3 : ZMod 3363512470710991)^3363512470710990 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3363512470710991-1) [2, 3, 5, 13, 8624390950541] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_8624390950541 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 8624390950541 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 3363512470710991)^1681756235355495 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3363512470710991)^1121170823570330 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3363512470710991)^672702494142198 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3363512470710991)^258731728516230 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3363512470710991)^390 ≠ 1
      reduce_mod_char; decide


theorem state_410 : Certified 1956182816339154996 13693279706316025843 :=
  skip_cert (n := 1956182816339149111) (x := 13693279706316031728) (t := 5885) state_409 (by decide) (by decide) (Factorization.mul prime_32569 (Factorization.mul prime_3363512470710991 Factorization.one)) (by decide)

theorem state_411 : Certified 1956182816339154997 13693279706315993274 :=
  jump_cert (n := 1956182816339154996) (x := 13693279706316025843) state_410 (by decide) (by decide) (by decide)

theorem prime_7333 : Nat.Prime 7333 := by
  apply lucas_primality 7333 (6 : ZMod 7333)
  · change (6 : ZMod 7333)^7332 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7333-1) [2, 2, 3, 13, 47] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_47 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 47 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 7333)^3666 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 7333)^2444 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 7333)^564 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 7333)^156 ≠ 1
      reduce_mod_char; decide


theorem prime_29333 : Nat.Prime 29333 := by
  apply lucas_primality 29333 (2 : ZMod 29333)
  · change (2 : ZMod 29333)^29332 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (29333-1) [2, 2, 7333] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7333 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7333 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 29333)^14666 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29333)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_762659 : Nat.Prime 762659 := by
  apply lucas_primality 762659 (2 : ZMod 762659)
  · change (2 : ZMod 762659)^762658 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (762659-1) [2, 13, 29333] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_29333 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 29333 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 762659)^381329 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 762659)^58666 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 762659)^26 ≠ 1
      reduce_mod_char; decide


theorem prime_32031679 : Nat.Prime 32031679 := by
  apply lucas_primality 32031679 (3 : ZMod 32031679)
  · change (3 : ZMod 32031679)^32031678 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (32031679-1) [2, 3, 7, 762659] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_762659 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 762659 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 32031679)^16015839 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 32031679)^10677226 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 32031679)^4575954 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 32031679)^42 ≠ 1
      reduce_mod_char; decide


theorem prime_16871 : Nat.Prime 16871 := by
  apply lucas_primality 16871 (17 : ZMod 16871)
  · change (17 : ZMod 16871)^16870 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16871-1) [2, 5, 7, 241] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_241 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 241 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (17 : ZMod 16871)^8435 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 16871)^3374 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 16871)^2410 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 16871)^70 ≠ 1
      reduce_mod_char; decide


theorem prime_28039603 : Nat.Prime 28039603 := by
  apply lucas_primality 28039603 (2 : ZMod 28039603)
  · change (2 : ZMod 28039603)^28039602 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (28039603-1) [2, 3, 277, 16871] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_277 (Factorization.mul prime_16871 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 277 ∨ q = 16871 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 28039603)^14019801 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28039603)^9346534 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28039603)^101226 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28039603)^1662 ≠ 1
      reduce_mod_char; decide


theorem prime_77725779517 : Nat.Prime 77725779517 := by
  apply lucas_primality 77725779517 (5 : ZMod 77725779517)
  · change (5 : ZMod 77725779517)^77725779516 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (77725779517-1) [2, 2, 3, 3, 7, 11, 28039603] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_28039603 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 28039603 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 77725779517)^38862889758 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 77725779517)^25908593172 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 77725779517)^11103682788 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 77725779517)^7065979956 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 77725779517)^2772 ≠ 1
      reduce_mod_char; decide


theorem prime_9958748878053276173 : Nat.Prime 9958748878053276173 := by
  apply lucas_primality 9958748878053276173 (2 : ZMod 9958748878053276173)
  · change (2 : ZMod 9958748878053276173)^9958748878053276172 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9958748878053276173-1) [2, 2, 32031679, 77725779517] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_32031679 (Factorization.mul prime_77725779517 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 32031679 ∨ q = 77725779517 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 9958748878053276173)^4979374439026638086 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9958748878053276173)^310903118068 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9958748878053276173)^128126716 ≠ 1
      reduce_mod_char; decide


theorem state_412 : Certified 1956182816339155004 13693279706315993267 :=
  skip_cert (n := 1956182816339154997) (x := 13693279706315993274) (t := 7) state_411 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_9958748878053276173 Factorization.one)) (by decide)

theorem state_413 : Certified 1956182816339155005 13693279706315993256 :=
  jump_cert (n := 1956182816339155004) (x := 13693279706315993267) state_412 (by decide) (by decide) (by decide)

theorem state_414 : Certified 1956182816339155006 13693279706315993253 :=
  jump_cert (n := 1956182816339155005) (x := 13693279706315993256) state_413 (by decide) (by decide) (by decide)

theorem prime_765659 : Nat.Prime 765659 := by
  apply lucas_primality 765659 (2 : ZMod 765659)
  · change (2 : ZMod 765659)^765658 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (765659-1) [2, 29, 43, 307] := (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_43 (Factorization.mul prime_307 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 43 ∨ q = 307 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 765659)^382829 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 765659)^26402 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 765659)^17806 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 765659)^2494 ≠ 1
      reduce_mod_char; decide


theorem prime_3699257 : Nat.Prime 3699257 := by
  apply lucas_primality 3699257 (5 : ZMod 3699257)
  · change (5 : ZMod 3699257)^3699256 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3699257-1) [2, 2, 2, 11, 127, 331] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_127 (Factorization.mul prime_331 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 127 ∨ q = 331 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 3699257)^1849628 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3699257)^336296 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3699257)^29128 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 3699257)^11176 ≠ 1
      reduce_mod_char; decide


theorem prime_7182888837360569 : Nat.Prime 7182888837360569 := by
  apply lucas_primality 7182888837360569 (3 : ZMod 7182888837360569)
  · change (3 : ZMod 7182888837360569)^7182888837360568 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7182888837360569-1) [2, 2, 2, 317, 765659, 3699257] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_317 (Factorization.mul prime_765659 (Factorization.mul prime_3699257 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 317 ∨ q = 765659 ∨ q = 3699257 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 7182888837360569)^3591444418680284 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7182888837360569)^22658955322904 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7182888837360569)^9381315752 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 7182888837360569)^1941711224 ≠ 1
      reduce_mod_char; decide


theorem state_415 : Certified 1956182816339155106 13693279706315993153 :=
  skip_cert (n := 1956182816339155006) (x := 13693279706315993253) (t := 100) state_414 (by decide) (by decide) (Factorization.mul prime_101 (Factorization.mul prime_151 (Factorization.mul prime_7182888837360569 Factorization.one))) (by decide)

theorem state_416 : Certified 1956182816339155107 13693279706315993052 :=
  jump_cert (n := 1956182816339155106) (x := 13693279706315993153) state_415 (by decide) (by decide) (by decide)

theorem state_417 : Certified 1956182816339155108 13693279706315993049 :=
  jump_cert (n := 1956182816339155107) (x := 13693279706315993052) state_416 (by decide) (by decide) (by decide)

theorem prime_739 : Nat.Prime 739 := by norm_num

theorem prime_119769731 : Nat.Prime 119769731 := by
  apply lucas_primality 119769731 (6 : ZMod 119769731)
  · change (6 : ZMod 119769731)^119769730 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (119769731-1) [2, 5, 19, 739, 853] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_19 (Factorization.mul prime_739 (Factorization.mul prime_853 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 19 ∨ q = 739 ∨ q = 853 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 119769731)^59884865 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 119769731)^23953946 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 119769731)^6303670 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 119769731)^162070 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 119769731)^140410 ≠ 1
      reduce_mod_char; decide


theorem prime_3079 : Nat.Prime 3079 := by norm_num

theorem prime_15555109 : Nat.Prime 15555109 := by
  apply lucas_primality 15555109 (6 : ZMod 15555109)
  · change (6 : ZMod 15555109)^15555108 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15555109-1) [2, 2, 3, 421, 3079] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_421 (Factorization.mul prime_3079 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 421 ∨ q = 3079 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 15555109)^7777554 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 15555109)^5185036 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 15555109)^36948 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 15555109)^5052 ≠ 1
      reduce_mod_char; decide


theorem prime_62220437 : Nat.Prime 62220437 := by
  apply lucas_primality 62220437 (2 : ZMod 62220437)
  · change (2 : ZMod 62220437)^62220436 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (62220437-1) [2, 2, 15555109] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_15555109 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 15555109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 62220437)^31110218 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 62220437)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_871086119 : Nat.Prime 871086119 := by
  apply lucas_primality 871086119 (7 : ZMod 871086119)
  · change (7 : ZMod 871086119)^871086118 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (871086119-1) [2, 7, 62220437] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_62220437 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 62220437 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 871086119)^435543059 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 871086119)^124440874 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 871086119)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_182928084991 : Nat.Prime 182928084991 := by
  apply lucas_primality 182928084991 (7 : ZMod 182928084991)
  · change (7 : ZMod 182928084991)^182928084990 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (182928084991-1) [2, 3, 5, 7, 871086119] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_871086119 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 871086119 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 182928084991)^91464042495 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 182928084991)^60976028330 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 182928084991)^36585616998 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 182928084991)^26132583570 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 182928084991)^210 ≠ 1
      reduce_mod_char; decide


theorem state_418 : Certified 1956182816339155112 13693279706315993045 :=
  skip_cert (n := 1956182816339155108) (x := 13693279706315993049) (t := 4) state_417 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_119769731 (Factorization.mul prime_182928084991 Factorization.one))) (by decide)

theorem state_419 : Certified 1956182816339155113 13693279706315993040 :=
  jump_cert (n := 1956182816339155112) (x := 13693279706315993045) state_418 (by decide) (by decide) (by decide)

theorem state_420 : Certified 1956182816339155114 13693279706315993037 :=
  jump_cert (n := 1956182816339155113) (x := 13693279706315993040) state_419 (by decide) (by decide) (by decide)

theorem prime_4019 : Nat.Prime 4019 := by norm_num

theorem prime_458917 : Nat.Prime 458917 := by
  apply lucas_primality 458917 (2 : ZMod 458917)
  · change (2 : ZMod 458917)^458916 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (458917-1) [2, 2, 3, 167, 229] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_167 (Factorization.mul prime_229 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 167 ∨ q = 229 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 458917)^229458 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 458917)^152972 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 458917)^2748 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 458917)^2004 ≠ 1
      reduce_mod_char; decide


theorem prime_6199 : Nat.Prime 6199 := by
  apply lucas_primality 6199 (3 : ZMod 6199)
  · change (3 : ZMod 6199)^6198 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6199-1) [2, 3, 1033] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1033 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1033 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 6199)^3099 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6199)^2066 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6199)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_2975521 : Nat.Prime 2975521 := by
  apply lucas_primality 2975521 (7 : ZMod 2975521)
  · change (7 : ZMod 2975521)^2975520 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2975521-1) [2, 2, 2, 2, 2, 3, 5, 6199] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_6199 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 6199 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 2975521)^1487760 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 2975521)^991840 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 2975521)^595104 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 2975521)^480 ≠ 1
      reduce_mod_char; decide


theorem state_421 : Certified 1956182816339157905 13693279706315990246 :=
  skip_cert (n := 1956182816339155114) (x := 13693279706315993037) (t := 2791) state_420 (by decide) (by decide) (Factorization.mul prime_4019 (Factorization.mul prime_19961 (Factorization.mul prime_458917 (Factorization.mul prime_2975521 Factorization.one)))) (by decide)

theorem state_422 : Certified 1956182816339157906 13693279706315986227 :=
  jump_cert (n := 1956182816339157905) (x := 13693279706315990246) state_421 (by decide) (by decide) (by decide)

theorem state_423 : Certified 1956182816339157907 13693279706315986224 :=
  jump_cert (n := 1956182816339157906) (x := 13693279706315986227) state_422 (by decide) (by decide) (by decide)

theorem prime_4703 : Nat.Prime 4703 := by norm_num

theorem prime_971 : Nat.Prime 971 := by norm_num

theorem prime_3407 : Nat.Prime 3407 := by norm_num

theorem prime_61905191 : Nat.Prime 61905191 := by
  apply lucas_primality 61905191 (23 : ZMod 61905191)
  · change (23 : ZMod 61905191)^61905190 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (61905191-1) [2, 5, 23, 79, 3407] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_23 (Factorization.mul prime_79 (Factorization.mul prime_3407 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 23 ∨ q = 79 ∨ q = 3407 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (23 : ZMod 61905191)^30952595 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 61905191)^12381038 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 61905191)^2691530 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 61905191)^783610 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 61905191)^18170 ≠ 1
      reduce_mod_char; decide


theorem prime_28131452135749 : Nat.Prime 28131452135749 := by
  apply lucas_primality 28131452135749 (2 : ZMod 28131452135749)
  · change (2 : ZMod 28131452135749)^28131452135748 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (28131452135749-1) [2, 2, 3, 3, 13, 971, 61905191] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_971 (Factorization.mul prime_61905191 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 971 ∨ q = 61905191 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 28131452135749)^14065726067874 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28131452135749)^9377150711916 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28131452135749)^2163957856596 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28131452135749)^28971629388 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 28131452135749)^454428 ≠ 1
      reduce_mod_char; decide


theorem prime_18257706276431001487 : Nat.Prime 18257706276431001487 := by
  apply lucas_primality 18257706276431001487 (3 : ZMod 18257706276431001487)
  · change (3 : ZMod 18257706276431001487)^18257706276431001486 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (18257706276431001487-1) [2, 3, 23, 4703, 28131452135749] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_4703 (Factorization.mul prime_28131452135749 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 4703 ∨ q = 28131452135749 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 18257706276431001487)^9128853138215500743 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18257706276431001487)^6085902092143667162 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18257706276431001487)^793813316366565282 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18257706276431001487)^3882140394733362 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 18257706276431001487)^649014 ≠ 1
      reduce_mod_char; decide


theorem prime_109546237658586008923 : Nat.Prime 109546237658586008923 := by
  apply lucas_primality 109546237658586008923 (3 : ZMod 109546237658586008923)
  · change (3 : ZMod 109546237658586008923)^109546237658586008922 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (109546237658586008923-1) [2, 3, 18257706276431001487] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_18257706276431001487 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 18257706276431001487 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 109546237658586008923)^54773118829293004461 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 109546237658586008923)^36515412552862002974 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 109546237658586008923)^6 ≠ 1
      reduce_mod_char; decide


theorem state_424 : Certified 15649462522655144131 0 :=
  skip_cert (n := 1956182816339157907) (x := 13693279706315986224) (t := 13693279706315986224) state_423 (by decide) (by decide) (Factorization.mul prime_109546237658586008923 Factorization.one) (by decide)

theorem state_425 : Certified 15649462522655144132 109546237658586008923 :=
  restart_cert (n := 15649462522655144131) state_424 (by decide) (fun _ => prime_109546237658586008923)

theorem prime_1087 : Nat.Prime 1087 := by norm_num

theorem prime_197837956681 : Nat.Prime 197837956681 := by
  apply lucas_primality 197837956681 (22 : ZMod 197837956681)
  · change (22 : ZMod 197837956681)^197837956680 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (197837956681-1) [2, 2, 2, 3, 5, 7, 7, 13, 1087, 2381] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_1087 (Factorization.mul prime_2381 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 1087 ∨ q = 2381 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (22 : ZMod 197837956681)^98918978340 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 197837956681)^65945985560 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 197837956681)^39567591336 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 197837956681)^28262565240 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 197837956681)^15218304360 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 197837956681)^182003640 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 197837956681)^83090280 ≠ 1
      reduce_mod_char; decide


theorem prime_188147 : Nat.Prime 188147 := by
  apply lucas_primality 188147 (2 : ZMod 188147)
  · change (2 : ZMod 188147)^188146 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (188147-1) [2, 7, 89, 151] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_89 (Factorization.mul prime_151 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 89 ∨ q = 151 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 188147)^94073 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 188147)^26878 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 188147)^2114 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 188147)^1246 ≠ 1
      reduce_mod_char; decide


theorem prime_1505177 : Nat.Prime 1505177 := by
  apply lucas_primality 1505177 (3 : ZMod 1505177)
  · change (3 : ZMod 1505177)^1505176 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1505177-1) [2, 2, 2, 188147] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_188147 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 188147 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 1505177)^752588 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1505177)^8 ≠ 1
      reduce_mod_char; decide


theorem state_426 : Certified 15649462522655144133 109546237658586008922 :=
  skip_cert (n := 15649462522655144132) (x := 109546237658586008923) (t := 1) state_425 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_109 (Factorization.mul prime_1505177 (Factorization.mul prime_197837956681 Factorization.one)))))) (by decide)

theorem state_427 : Certified 15649462522655144134 109546237658586008919 :=
  jump_cert (n := 15649462522655144133) (x := 109546237658586008922) state_426 (by decide) (by decide) (by decide)

theorem prime_50063161 : Nat.Prime 50063161 := by
  apply lucas_primality 50063161 (17 : ZMod 50063161)
  · change (17 : ZMod 50063161)^50063160 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (50063161-1) [2, 2, 2, 3, 5, 7, 107, 557] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_107 (Factorization.mul prime_557 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 107 ∨ q = 557 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (17 : ZMod 50063161)^25031580 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 50063161)^16687720 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 50063161)^10012632 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 50063161)^7151880 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 50063161)^467880 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 50063161)^89880 ≠ 1
      reduce_mod_char; decide


theorem prime_4651 : Nat.Prime 4651 := by norm_num

theorem prime_83719 : Nat.Prime 83719 := by
  apply lucas_primality 83719 (6 : ZMod 83719)
  · change (6 : ZMod 83719)^83718 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (83719-1) [2, 3, 3, 4651] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_4651 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 4651 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 83719)^41859 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 83719)^27906 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 83719)^18 ≠ 1
      reduce_mod_char; decide


theorem prime_8371901 : Nat.Prime 8371901 := by
  apply lucas_primality 8371901 (3 : ZMod 8371901)
  · change (3 : ZMod 8371901)^8371900 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8371901-1) [2, 2, 5, 5, 83719] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_83719 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 83719 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 8371901)^4185950 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8371901)^1674380 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8371901)^100 ≠ 1
      reduce_mod_char; decide


theorem state_428 : Certified 15649462522655144135 109546237658586008918 :=
  skip_cert (n := 15649462522655144134) (x := 109546237658586008919) (t := 1) state_427 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_433 (Factorization.mul prime_439 (Factorization.mul prime_8371901 (Factorization.mul prime_50063161 Factorization.one))))) (by decide)

theorem state_429 : Certified 15649462522655144136 109546237658586008907 :=
  jump_cert (n := 15649462522655144135) (x := 109546237658586008918) state_428 (by decide) (by decide) (by decide)

theorem state_430 : Certified 15649462522655144137 109546237658586008904 :=
  jump_cert (n := 15649462522655144136) (x := 109546237658586008907) state_429 (by decide) (by decide) (by decide)

theorem prime_9323 : Nat.Prime 9323 := by
  apply lucas_primality 9323 (2 : ZMod 9323)
  · change (2 : ZMod 9323)^9322 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9323-1) [2, 59, 79] := (Factorization.mul prime_2 (Factorization.mul prime_59 (Factorization.mul prime_79 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 59 ∨ q = 79 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 9323)^4661 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9323)^158 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9323)^118 ≠ 1
      reduce_mod_char; decide


theorem prime_4437749 : Nat.Prime 4437749 := by
  apply lucas_primality 4437749 (2 : ZMod 4437749)
  · change (2 : ZMod 4437749)^4437748 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4437749-1) [2, 2, 7, 17, 9323] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_17 (Factorization.mul prime_9323 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 17 ∨ q = 9323 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 4437749)^2218874 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4437749)^633964 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4437749)^261044 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4437749)^476 ≠ 1
      reduce_mod_char; decide


theorem prime_8875499 : Nat.Prime 8875499 := by
  apply lucas_primality 8875499 (2 : ZMod 8875499)
  · change (2 : ZMod 8875499)^8875498 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8875499-1) [2, 4437749] := (Factorization.mul prime_2 (Factorization.mul prime_4437749 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 4437749 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 8875499)^4437749 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8875499)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_313 : Nat.Prime 313 := by norm_num

theorem prime_153371 : Nat.Prime 153371 := by
  apply lucas_primality 153371 (6 : ZMod 153371)
  · change (6 : ZMod 153371)^153370 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (153371-1) [2, 5, 7, 7, 313] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_313 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 313 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 153371)^76685 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 153371)^30674 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 153371)^21910 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 153371)^490 ≠ 1
      reduce_mod_char; decide


theorem prime_5828099 : Nat.Prime 5828099 := by
  apply lucas_primality 5828099 (2 : ZMod 5828099)
  · change (2 : ZMod 5828099)^5828098 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5828099-1) [2, 19, 153371] := (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_153371 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 153371 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 5828099)^2914049 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5828099)^306742 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5828099)^38 ≠ 1
      reduce_mod_char; decide


theorem prime_3613421381 : Nat.Prime 3613421381 := by
  apply lucas_primality 3613421381 (2 : ZMod 3613421381)
  · change (2 : ZMod 3613421381)^3613421380 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3613421381-1) [2, 2, 5, 31, 5828099] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_31 (Factorization.mul prime_5828099 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 31 ∨ q = 5828099 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 3613421381)^1806710690 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3613421381)^722684276 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3613421381)^116561980 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3613421381)^620 ≠ 1
      reduce_mod_char; decide


theorem prime_98740352657207 : Nat.Prime 98740352657207 := by
  apply lucas_primality 98740352657207 (5 : ZMod 98740352657207)
  · change (5 : ZMod 98740352657207)^98740352657206 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (98740352657207-1) [2, 13, 1051, 3613421381] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_1051 (Factorization.mul prime_3613421381 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 1051 ∨ q = 3613421381 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 98740352657207)^49370176328603 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 98740352657207)^7595411742862 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 98740352657207)^93948955906 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 98740352657207)^27326 ≠ 1
      reduce_mod_char; decide


theorem state_431 : Certified 15649462522662910191 109546237658578242850 :=
  skip_cert (n := 15649462522655144137) (x := 109546237658586008904) (t := 7766054) state_430 (by decide) (by decide) (Factorization.mul prime_8875499 (Factorization.mul prime_98740352657207 Factorization.one)) (by decide)

theorem state_432 : Certified 15649462522662910192 109546237658569367351 :=
  jump_cert (n := 15649462522662910191) (x := 109546237658578242850) state_431 (by decide) (by decide) (by decide)

theorem prime_863 : Nat.Prime 863 := by norm_num

theorem prime_134851 : Nat.Prime 134851 := by
  apply lucas_primality 134851 (2 : ZMod 134851)
  · change (2 : ZMod 134851)^134850 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (134851-1) [2, 3, 5, 5, 29, 31] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_29 (Factorization.mul prime_31 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 29 ∨ q = 31 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 134851)^67425 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 134851)^44950 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 134851)^26970 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 134851)^4650 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 134851)^4350 ≠ 1
      reduce_mod_char; decide


theorem prime_172877 : Nat.Prime 172877 := by
  apply lucas_primality 172877 (2 : ZMod 172877)
  · change (2 : ZMod 172877)^172876 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (172877-1) [2, 2, 11, 3929] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_3929 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 3929 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 172877)^86438 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 172877)^15716 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 172877)^44 ≠ 1
      reduce_mod_char; decide


theorem prime_2420279 : Nat.Prime 2420279 := by
  apply lucas_primality 2420279 (7 : ZMod 2420279)
  · change (7 : ZMod 2420279)^2420278 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2420279-1) [2, 7, 172877] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_172877 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 172877 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 2420279)^1210139 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 2420279)^345754 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 2420279)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_4840559 : Nat.Prime 4840559 := by
  apply lucas_primality 4840559 (11 : ZMod 4840559)
  · change (11 : ZMod 4840559)^4840558 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4840559-1) [2, 2420279] := (Factorization.mul prime_2 (Factorization.mul prime_2420279 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2420279 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (11 : ZMod 4840559)^2420279 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 4840559)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_76612457493541913 : Nat.Prime 76612457493541913 := by
  apply lucas_primality 76612457493541913 (3 : ZMod 76612457493541913)
  · change (3 : ZMod 76612457493541913)^76612457493541912 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (76612457493541913-1) [2, 2, 2, 17, 863, 134851, 4840559] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_863 (Factorization.mul prime_134851 (Factorization.mul prime_4840559 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 863 ∨ q = 134851 ∨ q = 4840559 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 76612457493541913)^38306228746770956 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76612457493541913)^4506615146678936 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76612457493541913)^88774574152424 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76612457493541913)^568126728712 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76612457493541913)^15827192168 ≠ 1
      reduce_mod_char; decide


theorem state_433 : Certified 15649462522662910194 109546237658569367349 :=
  skip_cert (n := 15649462522662910192) (x := 109546237658569367351) (t := 2) state_432 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_41 (Factorization.mul prime_76612457493541913 Factorization.one))))) (by decide)

theorem state_434 : Certified 15649462522662910195 109546237658569367340 :=
  jump_cert (n := 15649462522662910194) (x := 109546237658569367349) state_433 (by decide) (by decide) (by decide)

theorem prime_1171 : Nat.Prime 1171 := by norm_num

theorem prime_3328459 : Nat.Prime 3328459 := by
  apply lucas_primality 3328459 (10 : ZMod 3328459)
  · change (10 : ZMod 3328459)^3328458 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3328459-1) [2, 3, 7, 19, 43, 97] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_19 (Factorization.mul prime_43 (Factorization.mul prime_97 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 19 ∨ q = 43 ∨ q = 97 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 3328459)^1664229 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 3328459)^1109486 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 3328459)^475494 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 3328459)^175182 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 3328459)^77406 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 3328459)^34314 ≠ 1
      reduce_mod_char; decide


theorem prime_15590501957 : Nat.Prime 15590501957 := by
  apply lucas_primality 15590501957 (2 : ZMod 15590501957)
  · change (2 : ZMod 15590501957)^15590501956 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15590501957-1) [2, 2, 1171, 3328459] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1171 (Factorization.mul prime_3328459 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1171 ∨ q = 3328459 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 15590501957)^7795250978 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15590501957)^13313836 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 15590501957)^4684 ≠ 1
      reduce_mod_char; decide


theorem prime_12933630975495889 : Nat.Prime 12933630975495889 := by
  apply lucas_primality 12933630975495889 (11 : ZMod 12933630975495889)
  · change (11 : ZMod 12933630975495889)^12933630975495888 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12933630975495889-1) [2, 2, 2, 2, 3, 3, 7, 823, 15590501957] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_823 (Factorization.mul prime_15590501957 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 823 ∨ q = 15590501957 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 12933630975495889)^6466815487747944 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 12933630975495889)^4311210325165296 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 12933630975495889)^1847661567927984 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 12933630975495889)^15715225972656 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 12933630975495889)^829584 ≠ 1
      reduce_mod_char; decide


theorem prime_67759 : Nat.Prime 67759 := by
  apply lucas_primality 67759 (6 : ZMod 67759)
  · change (6 : ZMod 67759)^67758 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (67759-1) [2, 3, 23, 491] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_491 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 491 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 67759)^33879 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 67759)^22586 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 67759)^2946 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 67759)^138 ≠ 1
      reduce_mod_char; decide


theorem state_435 : Certified 15649462522662919590 109546237658569357945 :=
  skip_cert (n := 15649462522662910195) (x := 109546237658569367340) (t := 9395) state_434 (by decide) (by decide) (Factorization.mul prime_67759 (Factorization.mul prime_12933630975495889 Factorization.one)) (by decide)

theorem state_436 : Certified 15649462522662919591 109546237658569290186 :=
  jump_cert (n := 15649462522662919590) (x := 109546237658569357945) state_435 (by decide) (by decide) (by decide)

theorem prime_8933 : Nat.Prime 8933 := by
  apply lucas_primality 8933 (2 : ZMod 8933)
  · change (2 : ZMod 8933)^8932 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8933-1) [2, 2, 7, 11, 29] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_29 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 29 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 8933)^4466 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8933)^1276 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8933)^812 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8933)^308 ≠ 1
      reduce_mod_char; decide


theorem prime_541 : Nat.Prime 541 := by norm_num

theorem prime_479327 : Nat.Prime 479327 := by
  apply lucas_primality 479327 (5 : ZMod 479327)
  · change (5 : ZMod 479327)^479326 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (479327-1) [2, 443, 541] := (Factorization.mul prime_2 (Factorization.mul prime_443 (Factorization.mul prime_541 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 443 ∨ q = 541 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 479327)^239663 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 479327)^1082 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 479327)^886 ≠ 1
      reduce_mod_char; decide


theorem prime_90113477 : Nat.Prime 90113477 := by
  apply lucas_primality 90113477 (2 : ZMod 90113477)
  · change (2 : ZMod 90113477)^90113476 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (90113477-1) [2, 2, 47, 479327] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_47 (Factorization.mul prime_479327 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 47 ∨ q = 479327 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 90113477)^45056738 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 90113477)^1917308 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 90113477)^188 ≠ 1
      reduce_mod_char; decide


theorem prime_101427944945167 : Nat.Prime 101427944945167 := by
  apply lucas_primality 101427944945167 (3 : ZMod 101427944945167)
  · change (3 : ZMod 101427944945167)^101427944945166 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (101427944945167-1) [2, 3, 3, 7, 8933, 90113477] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_8933 (Factorization.mul prime_90113477 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 8933 ∨ q = 90113477 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 101427944945167)^50713972472583 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 101427944945167)^33809314981722 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 101427944945167)^14489706420738 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 101427944945167)^11354298102 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 101427944945167)^1125558 ≠ 1
      reduce_mod_char; decide


theorem prime_6491388476490689 : Nat.Prime 6491388476490689 := by
  apply lucas_primality 6491388476490689 (3 : ZMod 6491388476490689)
  · change (3 : ZMod 6491388476490689)^6491388476490688 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6491388476490689-1) [2, 2, 2, 2, 2, 2, 101427944945167] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_101427944945167 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 101427944945167 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 6491388476490689)^3245694238245344 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6491388476490689)^64 ≠ 1
      reduce_mod_char; decide


theorem state_437 : Certified 15649462522662919592 109546237658569290185 :=
  skip_cert (n := 15649462522662919591) (x := 109546237658569290186) (t := 1) state_436 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_31 (Factorization.mul prime_67 (Factorization.mul prime_6491388476490689 Factorization.one))))) (by decide)

theorem state_438 : Certified 15649462522662919593 109546237658569289850 :=
  jump_cert (n := 15649462522662919592) (x := 109546237658569290185) state_437 (by decide) (by decide) (by decide)

theorem state_439 : Certified 15649462522662919594 109546237658569289847 :=
  jump_cert (n := 15649462522662919593) (x := 109546237658569289850) state_438 (by decide) (by decide) (by decide)

theorem prime_180731 : Nat.Prime 180731 := by
  apply lucas_primality 180731 (2 : ZMod 180731)
  · change (2 : ZMod 180731)^180730 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (180731-1) [2, 5, 11, 31, 53] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_31 (Factorization.mul prime_53 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 31 ∨ q = 53 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 180731)^90365 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 180731)^36146 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 180731)^16430 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 180731)^5830 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 180731)^3410 ≠ 1
      reduce_mod_char; decide


theorem prime_2551 : Nat.Prime 2551 := by norm_num

theorem prime_454079 : Nat.Prime 454079 := by
  apply lucas_primality 454079 (13 : ZMod 454079)
  · change (13 : ZMod 454079)^454078 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (454079-1) [2, 89, 2551] := (Factorization.mul prime_2 (Factorization.mul prime_89 (Factorization.mul prime_2551 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 89 ∨ q = 2551 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (13 : ZMod 454079)^227039 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 454079)^5102 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 454079)^178 ≠ 1
      reduce_mod_char; decide


theorem prime_1291 : Nat.Prime 1291 := by norm_num

theorem prime_1657 : Nat.Prime 1657 := by norm_num

theorem prime_8556749 : Nat.Prime 8556749 := by
  apply lucas_primality 8556749 (2 : ZMod 8556749)
  · change (2 : ZMod 8556749)^8556748 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8556749-1) [2, 2, 1291, 1657] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1291 (Factorization.mul prime_1657 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1291 ∨ q = 1657 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 8556749)^4278374 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8556749)^6628 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 8556749)^5164 ≠ 1
      reduce_mod_char; decide


theorem prime_68453993 : Nat.Prime 68453993 := by
  apply lucas_primality 68453993 (3 : ZMod 68453993)
  · change (3 : ZMod 68453993)^68453992 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (68453993-1) [2, 2, 2, 8556749] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_8556749 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 8556749 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 68453993)^34226996 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 68453993)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_876369901268625466093 : Nat.Prime 876369901268625466093 := by
  apply lucas_primality 876369901268625466093 (5 : ZMod 876369901268625466093)
  · change (5 : ZMod 876369901268625466093)^876369901268625466092 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (876369901268625466093-1) [2, 2, 3, 13, 180731, 454079, 68453993] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_180731 (Factorization.mul prime_454079 (Factorization.mul prime_68453993 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 180731 ∨ q = 454079 ∨ q = 68453993 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 876369901268625466093)^438184950634312733046 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 876369901268625466093)^292123300422875155364 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 876369901268625466093)^67413069328355805084 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 876369901268625466093)^4849029227241732 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 876369901268625466093)^1929994342985748 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 876369901268625466093)^12802319672844 ≠ 1
      reduce_mod_char; decide


theorem state_440 : Certified 125195700181232209441 0 :=
  skip_cert (n := 15649462522662919594) (x := 109546237658569289847) (t := 109546237658569289847) state_439 (by decide) (by decide) (Factorization.mul prime_876369901268625466093 Factorization.one) (by decide)

theorem state_441 : Certified 125195700181232209442 876369901268625466093 :=
  restart_cert (n := 125195700181232209441) state_440 (by decide) (fun _ => prime_876369901268625466093)

theorem prime_15727 : Nat.Prime 15727 := by
  apply lucas_primality 15727 (3 : ZMod 15727)
  · change (3 : ZMod 15727)^15726 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15727-1) [2, 3, 2621] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2621 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2621 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 15727)^7863 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15727)^5242 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15727)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_1941026341 : Nat.Prime 1941026341 := by
  apply lucas_primality 1941026341 (18 : ZMod 1941026341)
  · change (18 : ZMod 1941026341)^1941026340 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1941026341-1) [2, 2, 3, 5, 11, 11, 17, 15727] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_17 (Factorization.mul prime_15727 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 15727 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (18 : ZMod 1941026341)^970513170 ≠ 1
      reduce_mod_char; decide
    · change (18 : ZMod 1941026341)^647008780 ≠ 1
      reduce_mod_char; decide
    · change (18 : ZMod 1941026341)^388205268 ≠ 1
      reduce_mod_char; decide
    · change (18 : ZMod 1941026341)^176456940 ≠ 1
      reduce_mod_char; decide
    · change (18 : ZMod 1941026341)^114178020 ≠ 1
      reduce_mod_char; decide
    · change (18 : ZMod 1941026341)^123420 ≠ 1
      reduce_mod_char; decide


theorem prime_31785354488099141 : Nat.Prime 31785354488099141 := by
  apply lucas_primality 31785354488099141 (2 : ZMod 31785354488099141)
  · change (2 : ZMod 31785354488099141)^31785354488099140 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (31785354488099141-1) [2, 2, 5, 23, 97, 367, 1941026341] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_23 (Factorization.mul prime_97 (Factorization.mul prime_367 (Factorization.mul prime_1941026341 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 23 ∨ q = 97 ∨ q = 367 ∨ q = 1941026341 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 31785354488099141)^15892677244049570 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31785354488099141)^6357070897619828 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31785354488099141)^1381971934265180 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31785354488099141)^327684066887620 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31785354488099141)^86608595335420 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 31785354488099141)^16375540 ≠ 1
      reduce_mod_char; decide


theorem prime_70817769799484886149 : Nat.Prime 70817769799484886149 := by
  apply lucas_primality 70817769799484886149 (2 : ZMod 70817769799484886149)
  · change (2 : ZMod 70817769799484886149)^70817769799484886148 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (70817769799484886149-1) [2, 2, 557, 31785354488099141] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_557 (Factorization.mul prime_31785354488099141 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 557 ∨ q = 31785354488099141 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 70817769799484886149)^35408884899742443074 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 70817769799484886149)^127141417952396564 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 70817769799484886149)^2228 ≠ 1
      reduce_mod_char; decide


theorem state_442 : Certified 125195700181232209443 876369901268625466092 :=
  skip_cert (n := 125195700181232209442) (x := 876369901268625466093) (t := 1) state_441 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_70817769799484886149 Factorization.one)))) (by decide)

theorem state_443 : Certified 125195700181232209444 876369901268625466089 :=
  jump_cert (n := 125195700181232209443) (x := 876369901268625466092) state_442 (by decide) (by decide) (by decide)

theorem prime_7010959210149003728737 : Nat.Prime 7010959210149003728737 := by
  apply lucas_primality 7010959210149003728737 (5 : ZMod 7010959210149003728737)
  · change (5 : ZMod 7010959210149003728737)^7010959210149003728736 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7010959210149003728737-1) [2, 2, 2, 2, 2, 3, 13, 180731, 454079, 68453993] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_180731 (Factorization.mul prime_454079 (Factorization.mul prime_68453993 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 180731 ∨ q = 454079 ∨ q = 68453993 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 7010959210149003728737)^3505479605074501864368 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7010959210149003728737)^2336986403383001242912 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7010959210149003728737)^539304554626846440672 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7010959210149003728737)^38792233817933856 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7010959210149003728737)^15439954743885984 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7010959210149003728737)^102418557382752 ≠ 1
      reduce_mod_char; decide


theorem state_444 : Certified 1001565601449857675533 0 :=
  skip_cert (n := 125195700181232209444) (x := 876369901268625466089) (t := 876369901268625466089) state_443 (by decide) (by decide) (Factorization.mul prime_7010959210149003728737 Factorization.one) (by decide)

theorem state_445 : Certified 1001565601449857675534 7010959210149003728737 :=
  restart_cert (n := 1001565601449857675533) state_444 (by decide) (fun _ => prime_7010959210149003728737)

theorem prime_14281 : Nat.Prime 14281 := by
  apply lucas_primality 14281 (19 : ZMod 14281)
  · change (19 : ZMod 14281)^14280 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14281-1) [2, 2, 2, 3, 5, 7, 17] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_17 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 17 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (19 : ZMod 14281)^7140 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 14281)^4760 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 14281)^2856 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 14281)^2040 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 14281)^840 ≠ 1
      reduce_mod_char; decide


theorem prime_4673 : Nat.Prime 4673 := by norm_num

theorem prime_21701 : Nat.Prime 21701 := by
  apply lucas_primality 21701 (2 : ZMod 21701)
  · change (2 : ZMod 21701)^21700 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21701-1) [2, 2, 5, 5, 7, 31] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_31 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 31 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 21701)^10850 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21701)^4340 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21701)^3100 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 21701)^700 ≠ 1
      reduce_mod_char; decide


theorem prime_1302061 : Nat.Prime 1302061 := by
  apply lucas_primality 1302061 (2 : ZMod 1302061)
  · change (2 : ZMod 1302061)^1302060 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1302061-1) [2, 2, 3, 5, 21701] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_21701 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 21701 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1302061)^651030 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1302061)^434020 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1302061)^260412 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1302061)^60 ≠ 1
      reduce_mod_char; decide


theorem prime_609755194945343 : Nat.Prime 609755194945343 := by
  apply lucas_primality 609755194945343 (5 : ZMod 609755194945343)
  · change (5 : ZMod 609755194945343)^609755194945342 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (609755194945343-1) [2, 89, 563, 4673, 1302061] := (Factorization.mul prime_2 (Factorization.mul prime_89 (Factorization.mul prime_563 (Factorization.mul prime_4673 (Factorization.mul prime_1302061 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 89 ∨ q = 563 ∨ q = 4673 ∨ q = 1302061 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 609755194945343)^304877597472671 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 609755194945343)^6851181965678 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 609755194945343)^1083046527434 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 609755194945343)^130484741054 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 609755194945343)^468300022 ≠ 1
      reduce_mod_char; decide


theorem state_446 : Certified 1001565601449857675535 7010959210149003728736 :=
  skip_cert (n := 1001565601449857675534) (x := 7010959210149003728737) (t := 1) state_445 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_113 (Factorization.mul prime_14281 (Factorization.mul prime_609755194945343 Factorization.one))))) (by decide)

theorem state_447 : Certified 1001565601449857675536 7010959210149003728733 :=
  jump_cert (n := 1001565601449857675535) (x := 7010959210149003728736) state_446 (by decide) (by decide) (by decide)

theorem prime_45827 : Nat.Prime 45827 := by
  apply lucas_primality 45827 (2 : ZMod 45827)
  · change (2 : ZMod 45827)^45826 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (45827-1) [2, 11, 2083] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_2083 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 2083 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 45827)^22913 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45827)^4166 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45827)^22 ≠ 1
      reduce_mod_char; decide


theorem prime_11789 : Nat.Prime 11789 := by
  apply lucas_primality 11789 (2 : ZMod 11789)
  · change (2 : ZMod 11789)^11788 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11789-1) [2, 2, 7, 421] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_421 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 421 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 11789)^5894 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11789)^1684 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11789)^28 ≠ 1
      reduce_mod_char; decide


theorem prime_2161 : Nat.Prime 2161 := by norm_num

theorem prime_25933 : Nat.Prime 25933 := by
  apply lucas_primality 25933 (2 : ZMod 25933)
  · change (2 : ZMod 25933)^25932 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (25933-1) [2, 2, 3, 2161] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2161 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2161 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 25933)^12966 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 25933)^8644 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 25933)^12 ≠ 1
      reduce_mod_char; decide


theorem prime_55636191407 : Nat.Prime 55636191407 := by
  apply lucas_primality 55636191407 (5 : ZMod 55636191407)
  · change (5 : ZMod 55636191407)^55636191406 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (55636191407-1) [2, 241, 4451, 25933] := (Factorization.mul prime_2 (Factorization.mul prime_241 (Factorization.mul prime_4451 (Factorization.mul prime_25933 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 241 ∨ q = 4451 ∨ q = 25933 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 55636191407)^27818095703 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 55636191407)^230855566 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 55636191407)^12499706 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 55636191407)^2145382 ≠ 1
      reduce_mod_char; decide


theorem prime_103817133165463 : Nat.Prime 103817133165463 := by
  apply lucas_primality 103817133165463 (3 : ZMod 103817133165463)
  · change (3 : ZMod 103817133165463)^103817133165462 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (103817133165463-1) [2, 3, 311, 55636191407] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_311 (Factorization.mul prime_55636191407 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 311 ∨ q = 55636191407 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 103817133165463)^51908566582731 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 103817133165463)^34605711055154 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 103817133165463)^333817148442 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 103817133165463)^1866 ≠ 1
      reduce_mod_char; decide


theorem state_448 : Certified 1001565601449857682901 7010959210149003721368 :=
  skip_cert (n := 1001565601449857675536) (x := 7010959210149003728733) (t := 7365) state_447 (by decide) (by decide) (Factorization.mul prime_11789 (Factorization.mul prime_45827 (Factorization.mul prime_103817133165463 Factorization.one))) (by decide)

theorem state_449 : Certified 1001565601449857682902 7010959210149003709579 :=
  jump_cert (n := 1001565601449857682901) (x := 7010959210149003721368) state_448 (by decide) (by decide) (by decide)

theorem prime_5003 : Nat.Prime 5003 := by
  apply lucas_primality 5003 (2 : ZMod 5003)
  · change (2 : ZMod 5003)^5002 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5003-1) [2, 41, 61] := (Factorization.mul prime_2 (Factorization.mul prime_41 (Factorization.mul prime_61 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 41 ∨ q = 61 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 5003)^2501 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5003)^122 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5003)^82 ≠ 1
      reduce_mod_char; decide


theorem prime_10007 : Nat.Prime 10007 := by
  apply lucas_primality 10007 (5 : ZMod 10007)
  · change (5 : ZMod 10007)^10006 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10007-1) [2, 5003] := (Factorization.mul prime_2 (Factorization.mul prime_5003 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5003 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 10007)^5003 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 10007)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_240169 : Nat.Prime 240169 := by
  apply lucas_primality 240169 (7 : ZMod 240169)
  · change (7 : ZMod 240169)^240168 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (240169-1) [2, 2, 2, 3, 10007] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_10007 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 10007 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 240169)^120084 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 240169)^80056 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 240169)^24 ≠ 1
      reduce_mod_char; decide


theorem prime_5387 : Nat.Prime 5387 := by
  apply lucas_primality 5387 (2 : ZMod 5387)
  · change (2 : ZMod 5387)^5386 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5387-1) [2, 2693] := (Factorization.mul prime_2 (Factorization.mul prime_2693 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2693 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 5387)^2693 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5387)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_34543 : Nat.Prime 34543 := by
  apply lucas_primality 34543 (6 : ZMod 34543)
  · change (6 : ZMod 34543)^34542 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (34543-1) [2, 3, 3, 19, 101] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_101 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 101 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 34543)^17271 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 34543)^11514 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 34543)^1818 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 34543)^342 ≠ 1
      reduce_mod_char; decide


theorem prime_372166283 : Nat.Prime 372166283 := by
  apply lucas_primality 372166283 (2 : ZMod 372166283)
  · change (2 : ZMod 372166283)^372166282 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (372166283-1) [2, 5387, 34543] := (Factorization.mul prime_2 (Factorization.mul prime_5387 (Factorization.mul prime_34543 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5387 ∨ q = 34543 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 372166283)^186083141 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 372166283)^69086 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 372166283)^10774 ≠ 1
      reduce_mod_char; decide


theorem prime_539089 : Nat.Prime 539089 := by
  apply lucas_primality 539089 (7 : ZMod 539089)
  · change (7 : ZMod 539089)^539088 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (539089-1) [2, 2, 2, 2, 3, 11, 1021] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_1021 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 1021 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 539089)^269544 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 539089)^179696 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 539089)^49008 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 539089)^528 ≠ 1
      reduce_mod_char; decide


theorem prime_209166533 : Nat.Prime 209166533 := by
  apply lucas_primality 209166533 (2 : ZMod 209166533)
  · change (2 : ZMod 209166533)^209166532 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (209166533-1) [2, 2, 97, 539089] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_97 (Factorization.mul prime_539089 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 97 ∨ q = 539089 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 209166533)^104583266 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 209166533)^2156356 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 209166533)^388 ≠ 1
      reduce_mod_char; decide


theorem state_450 : Certified 1001565601449857682903 7010959210149003709578 :=
  skip_cert (n := 1001565601449857682902) (x := 7010959210149003709579) (t := 1) state_449 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_240169 (Factorization.mul prime_209166533 (Factorization.mul prime_372166283 Factorization.one)))) (by decide)

theorem state_451 : Certified 1001565601449857682904 7010959210149003709575 :=
  jump_cert (n := 1001565601449857682903) (x := 7010959210149003709578) state_450 (by decide) (by decide) (by decide)

theorem prime_13001 : Nat.Prime 13001 := by
  apply lucas_primality 13001 (3 : ZMod 13001)
  · change (3 : ZMod 13001)^13000 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13001-1) [2, 2, 2, 5, 5, 5, 13] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_13 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 13 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 13001)^6500 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 13001)^2600 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 13001)^1000 ≠ 1
      reduce_mod_char; decide


theorem prime_9859123 : Nat.Prime 9859123 := by
  apply lucas_primality 9859123 (2 : ZMod 9859123)
  · change (2 : ZMod 9859123)^9859122 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9859123-1) [2, 3, 3, 7, 13, 13, 463] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_13 (Factorization.mul prime_463 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 463 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 9859123)^4929561 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9859123)^3286374 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9859123)^1408446 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9859123)^758394 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9859123)^21294 ≠ 1
      reduce_mod_char; decide


theorem prime_3779 : Nat.Prime 3779 := by norm_num

theorem prime_7559 : Nat.Prime 7559 := by
  apply lucas_primality 7559 (13 : ZMod 7559)
  · change (13 : ZMod 7559)^7558 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7559-1) [2, 3779] := (Factorization.mul prime_2 (Factorization.mul prime_3779 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3779 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (13 : ZMod 7559)^3779 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 7559)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_771019 : Nat.Prime 771019 := by
  apply lucas_primality 771019 (22 : ZMod 771019)
  · change (22 : ZMod 771019)^771018 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (771019-1) [2, 3, 17, 7559] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_7559 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 7559 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (22 : ZMod 771019)^385509 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 771019)^257006 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 771019)^45354 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 771019)^102 ≠ 1
      reduce_mod_char; decide


theorem prime_40092989 : Nat.Prime 40092989 := by
  apply lucas_primality 40092989 (2 : ZMod 40092989)
  · change (2 : ZMod 40092989)^40092988 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (40092989-1) [2, 2, 13, 771019] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_771019 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 771019 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 40092989)^20046494 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 40092989)^3084076 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 40092989)^52 ≠ 1
      reduce_mod_char; decide


theorem prime_56087673681192029747359 : Nat.Prime 56087673681192029747359 := by
  apply lucas_primality 56087673681192029747359 (3 : ZMod 56087673681192029747359)
  · change (3 : ZMod 56087673681192029747359)^56087673681192029747358 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (56087673681192029747359-1) [2, 3, 17, 107, 13001, 9859123, 40092989] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_107 (Factorization.mul prime_13001 (Factorization.mul prime_9859123 (Factorization.mul prime_40092989 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 107 ∨ q = 13001 ∨ q = 9859123 ∨ q = 40092989 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 56087673681192029747359)^28043836840596014873679 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56087673681192029747359)^18695891227064009915786 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56087673681192029747359)^3299274922423060573374 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56087673681192029747359)^524183866179364763994 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56087673681192029747359)^4314104582816093358 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56087673681192029747359)^5688911040179946 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 56087673681192029747359)^1398939691954422 ≠ 1
      reduce_mod_char; decide


theorem state_452 : Certified 8012524811598861392479 0 :=
  skip_cert (n := 1001565601449857682904) (x := 7010959210149003709575) (t := 7010959210149003709575) state_451 (by decide) (by decide) (Factorization.mul prime_56087673681192029747359 Factorization.one) (by decide)

theorem state_453 : Certified 8012524811598861392480 56087673681192029747359 :=
  restart_cert (n := 8012524811598861392479) state_452 (by decide) (fun _ => prime_56087673681192029747359)

theorem prime_4259 : Nat.Prime 4259 := by norm_num

theorem prime_596261 : Nat.Prime 596261 := by
  apply lucas_primality 596261 (2 : ZMod 596261)
  · change (2 : ZMod 596261)^596260 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (596261-1) [2, 2, 5, 7, 4259] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_4259 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 7 ∨ q = 4259 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 596261)^298130 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 596261)^119252 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 596261)^85180 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 596261)^140 ≠ 1
      reduce_mod_char; decide


theorem prime_1996018280639 : Nat.Prime 1996018280639 := by
  apply lucas_primality 1996018280639 (11 : ZMod 1996018280639)
  · change (11 : ZMod 1996018280639)^1996018280638 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1996018280639-1) [2, 23, 61, 1193, 596261] := (Factorization.mul prime_2 (Factorization.mul prime_23 (Factorization.mul prime_61 (Factorization.mul prime_1193 (Factorization.mul prime_596261 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 23 ∨ q = 61 ∨ q = 1193 ∨ q = 596261 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (11 : ZMod 1996018280639)^998009140319 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1996018280639)^86783403506 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1996018280639)^32721611158 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1996018280639)^1673108366 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 1996018280639)^3347558 ≠ 1
      reduce_mod_char; decide


theorem prime_59880548419171 : Nat.Prime 59880548419171 := by
  apply lucas_primality 59880548419171 (2 : ZMod 59880548419171)
  · change (2 : ZMod 59880548419171)^59880548419170 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (59880548419171-1) [2, 3, 5, 1996018280639] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_1996018280639 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 1996018280639 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 59880548419171)^29940274209585 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 59880548419171)^19960182806390 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 59880548419171)^11976109683834 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 59880548419171)^30 ≠ 1
      reduce_mod_char; decide


theorem prime_509 : Nat.Prime 509 := by norm_num

theorem state_454 : Certified 8012524811598861392481 56087673681192029747358 :=
  skip_cert (n := 8012524811598861392480) (x := 56087673681192029747359) (t := 1) state_453 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_509 (Factorization.mul prime_28697 (Factorization.mul prime_59880548419171 Factorization.one))))))) (by decide)

theorem state_455 : Certified 8012524811598861392482 56087673681192029747355 :=
  jump_cert (n := 8012524811598861392481) (x := 56087673681192029747358) state_454 (by decide) (by decide) (by decide)

theorem state_456 : Certified 8012524811598861392483 56087673681192029747350 :=
  jump_cert (n := 8012524811598861392482) (x := 56087673681192029747355) state_455 (by decide) (by decide) (by decide)

theorem prime_39043 : Nat.Prime 39043 := by
  apply lucas_primality 39043 (2 : ZMod 39043)
  · change (2 : ZMod 39043)^39042 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (39043-1) [2, 3, 3, 3, 3, 241] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_241 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 241 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 39043)^19521 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 39043)^13014 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 39043)^162 ≠ 1
      reduce_mod_char; decide


theorem prime_18714141672073 : Nat.Prime 18714141672073 := by
  apply lucas_primality 18714141672073 (20 : ZMod 18714141672073)
  · change (20 : ZMod 18714141672073)^18714141672072 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (18714141672073-1) [2, 2, 2, 3, 7, 11, 181, 1433, 39043] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_181 (Factorization.mul prime_1433 (Factorization.mul prime_39043 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 181 ∨ q = 1433 ∨ q = 39043 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (20 : ZMod 18714141672073)^9357070836036 ≠ 1
      reduce_mod_char; decide
    · change (20 : ZMod 18714141672073)^6238047224024 ≠ 1
      reduce_mod_char; decide
    · change (20 : ZMod 18714141672073)^2673448810296 ≠ 1
      reduce_mod_char; decide
    · change (20 : ZMod 18714141672073)^1701285606552 ≠ 1
      reduce_mod_char; decide
    · change (20 : ZMod 18714141672073)^103393047912 ≠ 1
      reduce_mod_char; decide
    · change (20 : ZMod 18714141672073)^13059414984 ≠ 1
      reduce_mod_char; decide
    · change (20 : ZMod 18714141672073)^479321304 ≠ 1
      reduce_mod_char; decide


theorem prime_1543 : Nat.Prime 1543 := by norm_num

theorem prime_357977 : Nat.Prime 357977 := by
  apply lucas_primality 357977 (3 : ZMod 357977)
  · change (3 : ZMod 357977)^357976 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (357977-1) [2, 2, 2, 29, 1543] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_1543 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 1543 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 357977)^178988 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 357977)^12344 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 357977)^232 ≠ 1
      reduce_mod_char; decide


theorem prime_2147863 : Nat.Prime 2147863 := by
  apply lucas_primality 2147863 (3 : ZMod 2147863)
  · change (3 : ZMod 2147863)^2147862 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2147863-1) [2, 3, 357977] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_357977 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 357977 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 2147863)^1073931 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2147863)^715954 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2147863)^6 ≠ 1
      reduce_mod_char; decide


theorem state_457 : Certified 8012524811598861392484 56087673681192029747349 :=
  skip_cert (n := 8012524811598861392483) (x := 56087673681192029747350) (t := 1) state_456 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_61 (Factorization.mul prime_61 (Factorization.mul prime_2147863 (Factorization.mul prime_18714141672073 Factorization.one))))) (by decide)

theorem state_458 : Certified 8012524811598861392485 56087673681192029747346 :=
  jump_cert (n := 8012524811598861392484) (x := 56087673681192029747349) state_457 (by decide) (by decide) (by decide)

theorem prime_10243 : Nat.Prime 10243 := by
  apply lucas_primality 10243 (7 : ZMod 10243)
  · change (7 : ZMod 10243)^10242 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10243-1) [2, 3, 3, 569] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_569 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 569 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 10243)^5121 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 10243)^3414 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 10243)^18 ≠ 1
      reduce_mod_char; decide


theorem prime_3895652995921 : Nat.Prime 3895652995921 := by
  apply lucas_primality 3895652995921 (23 : ZMod 3895652995921)
  · change (23 : ZMod 3895652995921)^3895652995920 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3895652995921-1) [2, 2, 2, 2, 3, 3, 5, 7, 59, 1279, 10243] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_59 (Factorization.mul prime_1279 (Factorization.mul prime_10243 Factorization.one)))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 59 ∨ q = 1279 ∨ q = 10243 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (23 : ZMod 3895652995921)^1947826497960 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 3895652995921)^1298550998640 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 3895652995921)^779130599184 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 3895652995921)^556521856560 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 3895652995921)^66028016880 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 3895652995921)^3045858480 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 3895652995921)^380323440 ≠ 1
      reduce_mod_char; decide


theorem prime_1101179 : Nat.Prime 1101179 := by
  apply lucas_primality 1101179 (7 : ZMod 1101179)
  · change (7 : ZMod 1101179)^1101178 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1101179-1) [2, 13, 41, 1033] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_41 (Factorization.mul prime_1033 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 41 ∨ q = 1033 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 1101179)^550589 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1101179)^84706 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1101179)^26858 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1101179)^1066 ≠ 1
      reduce_mod_char; decide


theorem prime_104597 : Nat.Prime 104597 := by
  apply lucas_primality 104597 (2 : ZMod 104597)
  · change (2 : ZMod 104597)^104596 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (104597-1) [2, 2, 79, 331] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_79 (Factorization.mul prime_331 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 79 ∨ q = 331 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 104597)^52298 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 104597)^1324 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 104597)^316 ≠ 1
      reduce_mod_char; decide


theorem state_459 : Certified 8012524811598861431702 56087673681192029708129 :=
  skip_cert (n := 8012524811598861392485) (x := 56087673681192029747346) (t := 39217) state_458 (by decide) (by decide) (Factorization.mul prime_104597 (Factorization.mul prime_1101179 (Factorization.mul prime_3895652995921 Factorization.one))) (by decide)

theorem state_460 : Certified 8012524811598861431703 56087673681192029603532 :=
  jump_cert (n := 8012524811598861431702) (x := 56087673681192029708129) state_459 (by decide) (by decide) (by decide)

theorem state_461 : Certified 8012524811598861431704 56087673681192029603529 :=
  jump_cert (n := 8012524811598861431703) (x := 56087673681192029603532) state_460 (by decide) (by decide) (by decide)

theorem prime_3089 : Nat.Prime 3089 := by norm_num

theorem prime_98849 : Nat.Prime 98849 := by
  apply lucas_primality 98849 (3 : ZMod 98849)
  · change (3 : ZMod 98849)^98848 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (98849-1) [2, 2, 2, 2, 2, 3089] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3089 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3089 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 98849)^49424 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 98849)^32 ≠ 1
      reduce_mod_char; decide


theorem prime_12697 : Nat.Prime 12697 := by
  apply lucas_primality 12697 (7 : ZMod 12697)
  · change (7 : ZMod 12697)^12696 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12697-1) [2, 2, 2, 3, 23, 23] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_23 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 12697)^6348 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 12697)^4232 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 12697)^552 ≠ 1
      reduce_mod_char; decide


theorem prime_398863559 : Nat.Prime 398863559 := by
  apply lucas_primality 398863559 (17 : ZMod 398863559)
  · change (17 : ZMod 398863559)^398863558 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (398863559-1) [2, 113, 139, 12697] := (Factorization.mul prime_2 (Factorization.mul prime_113 (Factorization.mul prime_139 (Factorization.mul prime_12697 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 113 ∨ q = 139 ∨ q = 12697 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (17 : ZMod 398863559)^199431779 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 398863559)^3529766 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 398863559)^2869522 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 398863559)^31414 ≠ 1
      reduce_mod_char; decide


theorem prime_105311945482771 : Nat.Prime 105311945482771 := by
  apply lucas_primality 105311945482771 (3 : ZMod 105311945482771)
  · change (3 : ZMod 105311945482771)^105311945482770 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (105311945482771-1) [2, 3, 5, 13, 677, 398863559] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_677 (Factorization.mul prime_398863559 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 677 ∨ q = 398863559 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 105311945482771)^52655972741385 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105311945482771)^35103981827590 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105311945482771)^21062389096554 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105311945482771)^8100918883290 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105311945482771)^155556788010 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 105311945482771)^264030 ≠ 1
      reduce_mod_char; decide


theorem prime_43103 : Nat.Prime 43103 := by
  apply lucas_primality 43103 (5 : ZMod 43103)
  · change (5 : ZMod 43103)^43102 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (43103-1) [2, 23, 937] := (Factorization.mul prime_2 (Factorization.mul prime_23 (Factorization.mul prime_937 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 23 ∨ q = 937 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 43103)^21551 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 43103)^1874 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 43103)^46 ≠ 1
      reduce_mod_char; decide


theorem state_462 : Certified 8012524811598861438670 56087673681192029596563 :=
  skip_cert (n := 8012524811598861431704) (x := 56087673681192029603529) (t := 6966) state_461 (by decide) (by decide) (Factorization.mul prime_43103 (Factorization.mul prime_98849 (Factorization.mul prime_105311945482771 Factorization.one))) (by decide)

theorem state_463 : Certified 8012524811598861438671 56087673681192029553460 :=
  jump_cert (n := 8012524811598861438670) (x := 56087673681192029596563) state_462 (by decide) (by decide) (by decide)

theorem prime_57493 : Nat.Prime 57493 := by
  apply lucas_primality 57493 (5 : ZMod 57493)
  · change (5 : ZMod 57493)^57492 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (57493-1) [2, 2, 3, 3, 1597] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_1597 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1597 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 57493)^28746 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 57493)^19164 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 57493)^36 ≠ 1
      reduce_mod_char; decide


theorem prime_6439217 : Nat.Prime 6439217 := by
  apply lucas_primality 6439217 (3 : ZMod 6439217)
  · change (3 : ZMod 6439217)^6439216 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6439217-1) [2, 2, 2, 2, 7, 57493] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_57493 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 57493 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 6439217)^3219608 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6439217)^919888 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6439217)^112 ≠ 1
      reduce_mod_char; decide


theorem prime_167419643 : Nat.Prime 167419643 := by
  apply lucas_primality 167419643 (2 : ZMod 167419643)
  · change (2 : ZMod 167419643)^167419642 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (167419643-1) [2, 13, 6439217] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_6439217 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 6439217 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 167419643)^83709821 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 167419643)^12878434 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 167419643)^26 ≠ 1
      reduce_mod_char; decide


theorem prime_698139911311 : Nat.Prime 698139911311 := by
  apply lucas_primality 698139911311 (21 : ZMod 698139911311)
  · change (21 : ZMod 698139911311)^698139911310 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (698139911311-1) [2, 3, 5, 139, 167419643] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_139 (Factorization.mul prime_167419643 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 139 ∨ q = 167419643 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (21 : ZMod 698139911311)^349069955655 ≠ 1
      reduce_mod_char; decide
    · change (21 : ZMod 698139911311)^232713303770 ≠ 1
      reduce_mod_char; decide
    · change (21 : ZMod 698139911311)^139627982262 ≠ 1
      reduce_mod_char; decide
    · change (21 : ZMod 698139911311)^5022589290 ≠ 1
      reduce_mod_char; decide
    · change (21 : ZMod 698139911311)^4170 ≠ 1
      reduce_mod_char; decide


theorem prime_4188839467867 : Nat.Prime 4188839467867 := by
  apply lucas_primality 4188839467867 (2 : ZMod 4188839467867)
  · change (2 : ZMod 4188839467867)^4188839467866 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4188839467867-1) [2, 3, 698139911311] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_698139911311 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 698139911311 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 4188839467867)^2094419733933 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4188839467867)^1396279822622 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4188839467867)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_149911 : Nat.Prime 149911 := by
  apply lucas_primality 149911 (3 : ZMod 149911)
  · change (3 : ZMod 149911)^149910 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (149911-1) [2, 3, 5, 19, 263] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_19 (Factorization.mul prime_263 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 19 ∨ q = 263 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 149911)^74955 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 149911)^49970 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 149911)^29982 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 149911)^7890 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 149911)^570 ≠ 1
      reduce_mod_char; decide


theorem prime_111233963 : Nat.Prime 111233963 := by
  apply lucas_primality 111233963 (2 : ZMod 111233963)
  · change (2 : ZMod 111233963)^111233962 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (111233963-1) [2, 7, 53, 149911] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_53 (Factorization.mul prime_149911 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 53 ∨ q = 149911 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 111233963)^55616981 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 111233963)^15890566 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 111233963)^2098754 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 111233963)^742 ≠ 1
      reduce_mod_char; decide


theorem state_464 : Certified 8012524811598861438672 56087673681192029553459 :=
  skip_cert (n := 8012524811598861438671) (x := 56087673681192029553460) (t := 1) state_463 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_107 (Factorization.mul prime_111233963 (Factorization.mul prime_4188839467867 Factorization.one))))) (by decide)

theorem state_465 : Certified 8012524811598861438673 56087673681192029553456 :=
  jump_cert (n := 8012524811598861438672) (x := 56087673681192029553459) state_464 (by decide) (by decide) (by decide)

theorem prime_22603391 : Nat.Prime 22603391 := by
  apply lucas_primality 22603391 (13 : ZMod 22603391)
  · change (13 : ZMod 22603391)^22603390 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (22603391-1) [2, 5, 83, 113, 241] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_83 (Factorization.mul prime_113 (Factorization.mul prime_241 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 83 ∨ q = 113 ∨ q = 241 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 22603391)^11301695 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 22603391)^4520678 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 22603391)^272330 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 22603391)^200030 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 22603391)^93790 ≠ 1
      reduce_mod_char; decide


theorem prime_941 : Nat.Prime 941 := by norm_num

theorem prime_254071 : Nat.Prime 254071 := by
  apply lucas_primality 254071 (3 : ZMod 254071)
  · change (3 : ZMod 254071)^254070 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (254071-1) [2, 3, 3, 3, 5, 941] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_941 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 941 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 254071)^127035 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 254071)^84690 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 254071)^50814 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 254071)^270 ≠ 1
      reduce_mod_char; decide


theorem prime_35061799 : Nat.Prime 35061799 := by
  apply lucas_primality 35061799 (3 : ZMod 35061799)
  · change (3 : ZMod 35061799)^35061798 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (35061799-1) [2, 3, 23, 254071] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_254071 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 254071 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 35061799)^17530899 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 35061799)^11687266 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 35061799)^1524426 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 35061799)^138 ≠ 1
      reduce_mod_char; decide


theorem prime_1730853965481533257 : Nat.Prime 1730853965481533257 := by
  apply lucas_primality 1730853965481533257 (5 : ZMod 1730853965481533257)
  · change (5 : ZMod 1730853965481533257)^1730853965481533256 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1730853965481533257-1) [2, 2, 2, 3, 7, 13, 22603391, 35061799] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_22603391 (Factorization.mul prime_35061799 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 22603391 ∨ q = 35061799 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 1730853965481533257)^865426982740766628 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1730853965481533257)^576951321827177752 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1730853965481533257)^247264852211647608 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1730853965481533257)^133142612729348712 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1730853965481533257)^76574969016 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1730853965481533257)^49365805944 ≠ 1
      reduce_mod_char; decide


theorem prime_137 : Nat.Prime 137 := by norm_num

theorem prime_11783 : Nat.Prime 11783 := by
  apply lucas_primality 11783 (5 : ZMod 11783)
  · change (5 : ZMod 11783)^11782 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11783-1) [2, 43, 137] := (Factorization.mul prime_2 (Factorization.mul prime_43 (Factorization.mul prime_137 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 43 ∨ q = 137 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 11783)^5891 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11783)^274 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11783)^86 ≠ 1
      reduce_mod_char; decide


theorem prime_23567 : Nat.Prime 23567 := by
  apply lucas_primality 23567 (5 : ZMod 23567)
  · change (5 : ZMod 23567)^23566 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (23567-1) [2, 11783] := (Factorization.mul prime_2 (Factorization.mul prime_11783 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11783 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 23567)^11783 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 23567)^2 ≠ 1
      reduce_mod_char; decide


theorem state_466 : Certified 8012524811598861438683 56087673681192029553446 :=
  skip_cert (n := 8012524811598861438673) (x := 56087673681192029553456) (t := 10) state_465 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_23567 (Factorization.mul prime_1730853965481533257 Factorization.one))) (by decide)

theorem state_467 : Certified 8012524811598861438684 56087673681192029553435 :=
  jump_cert (n := 8012524811598861438683) (x := 56087673681192029553446) state_466 (by decide) (by decide) (by decide)

theorem state_468 : Certified 8012524811598861438685 56087673681192029553432 :=
  jump_cert (n := 8012524811598861438684) (x := 56087673681192029553435) state_467 (by decide) (by decide) (by decide)

theorem prime_1109 : Nat.Prime 1109 := by norm_num

theorem prime_17761 : Nat.Prime 17761 := by
  apply lucas_primality 17761 (19 : ZMod 17761)
  · change (19 : ZMod 17761)^17760 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (17761-1) [2, 2, 2, 2, 2, 3, 5, 37] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_37 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 37 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (19 : ZMod 17761)^8880 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 17761)^5920 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 17761)^3552 ≠ 1
      reduce_mod_char; decide
    · change (19 : ZMod 17761)^480 ≠ 1
      reduce_mod_char; decide


theorem prime_720848311 : Nat.Prime 720848311 := by
  apply lucas_primality 720848311 (3 : ZMod 720848311)
  · change (3 : ZMod 720848311)^720848310 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (720848311-1) [2, 3, 5, 7, 7, 13, 67, 563] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_67 (Factorization.mul prime_563 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 ∨ q = 67 ∨ q = 563 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 720848311)^360424155 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 720848311)^240282770 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 720848311)^144169662 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 720848311)^102978330 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 720848311)^55449870 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 720848311)^10758930 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 720848311)^1280370 ≠ 1
      reduce_mod_char; decide


theorem prime_11727535956130637 : Nat.Prime 11727535956130637 := by
  apply lucas_primality 11727535956130637 (2 : ZMod 11727535956130637)
  · change (2 : ZMod 11727535956130637)^11727535956130636 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11727535956130637-1) [2, 2, 229, 17761, 720848311] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_229 (Factorization.mul prime_17761 (Factorization.mul prime_720848311 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 229 ∨ q = 17761 ∨ q = 720848311 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 11727535956130637)^5863767978065318 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11727535956130637)^51211947406684 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11727535956130637)^660297052876 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11727535956130637)^16269076 ≠ 1
      reduce_mod_char; decide


theorem prime_78035024252093258599 : Nat.Prime 78035024252093258599 := by
  apply lucas_primality 78035024252093258599 (3 : ZMod 78035024252093258599)
  · change (3 : ZMod 78035024252093258599)^78035024252093258598 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (78035024252093258599-1) [2, 3, 1109, 11727535956130637] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_1109 (Factorization.mul prime_11727535956130637 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 1109 ∨ q = 11727535956130637 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 78035024252093258599)^39017512126046629299 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 78035024252093258599)^26011674750697752866 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 78035024252093258599)^70365215736783822 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 78035024252093258599)^6654 ≠ 1
      reduce_mod_char; decide


theorem prime_780350242520932585991 : Nat.Prime 780350242520932585991 := by
  apply lucas_primality 780350242520932585991 (11 : ZMod 780350242520932585991)
  · change (11 : ZMod 780350242520932585991)^780350242520932585990 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (780350242520932585991-1) [2, 5, 78035024252093258599] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_78035024252093258599 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 78035024252093258599 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (11 : ZMod 780350242520932585991)^390175121260466292995 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 780350242520932585991)^156070048504186517198 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 780350242520932585991)^10 ≠ 1
      reduce_mod_char; decide


theorem state_469 : Certified 8012524811598861438687 56087673681192029553430 :=
  skip_cert (n := 8012524811598861438685) (x := 56087673681192029553432) (t := 2) state_468 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_23 (Factorization.mul prime_780350242520932585991 Factorization.one)))) (by decide)

theorem state_470 : Certified 8012524811598861438688 56087673681192029553315 :=
  jump_cert (n := 8012524811598861438687) (x := 56087673681192029553430) state_469 (by decide) (by decide) (by decide)

theorem prime_75079 : Nat.Prime 75079 := by
  apply lucas_primality 75079 (3 : ZMod 75079)
  · change (3 : ZMod 75079)^75078 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (75079-1) [2, 3, 3, 43, 97] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_43 (Factorization.mul prime_97 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 43 ∨ q = 97 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 75079)^37539 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75079)^25026 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75079)^1746 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75079)^774 ≠ 1
      reduce_mod_char; decide


theorem prime_7507 : Nat.Prime 7507 := by
  apply lucas_primality 7507 (2 : ZMod 7507)
  · change (2 : ZMod 7507)^7506 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7507-1) [2, 3, 3, 3, 139] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_139 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 139 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 7507)^3753 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7507)^2502 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7507)^54 ≠ 1
      reduce_mod_char; decide


theorem prime_30029 : Nat.Prime 30029 := by
  apply lucas_primality 30029 (2 : ZMod 30029)
  · change (2 : ZMod 30029)^30028 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (30029-1) [2, 2, 7507] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7507 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7507 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 30029)^15014 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 30029)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_75307 : Nat.Prime 75307 := by
  apply lucas_primality 75307 (3 : ZMod 75307)
  · change (3 : ZMod 75307)^75306 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (75307-1) [2, 3, 7, 11, 163] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_163 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 163 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 75307)^37653 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75307)^25102 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75307)^10758 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75307)^6846 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75307)^462 ≠ 1
      reduce_mod_char; decide


theorem prime_11700900433 : Nat.Prime 11700900433 := by
  apply lucas_primality 11700900433 (5 : ZMod 11700900433)
  · change (5 : ZMod 11700900433)^11700900432 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11700900433-1) [2, 2, 2, 2, 3, 3, 13, 83, 75307] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_83 (Factorization.mul prime_75307 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 83 ∨ q = 75307 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 11700900433)^5850450216 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11700900433)^3900300144 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11700900433)^900069264 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11700900433)^140974704 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11700900433)^155376 ≠ 1
      reduce_mod_char; decide


theorem state_471 : Certified 8012524811598861438705 56087673681192029553298 :=
  skip_cert (n := 8012524811598861438688) (x := 56087673681192029553315) (t := 17) state_470 (by decide) (by decide) (Factorization.mul prime_73 (Factorization.mul prime_233 (Factorization.mul prime_30029 (Factorization.mul prime_75079 (Factorization.mul prime_11700900433 Factorization.one))))) (by decide)

theorem state_472 : Certified 8012524811598861438706 56087673681192029553225 :=
  jump_cert (n := 8012524811598861438705) (x := 56087673681192029553298) state_471 (by decide) (by decide) (by decide)

theorem prime_3821 : Nat.Prime 3821 := by norm_num

theorem prime_1054597 : Nat.Prime 1054597 := by
  apply lucas_primality 1054597 (2 : ZMod 1054597)
  · change (2 : ZMod 1054597)^1054596 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1054597-1) [2, 2, 3, 23, 3821] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_3821 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 3821 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1054597)^527298 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1054597)^351532 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1054597)^45852 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1054597)^276 ≠ 1
      reduce_mod_char; decide


theorem prime_31051 : Nat.Prime 31051 := by
  apply lucas_primality 31051 (11 : ZMod 31051)
  · change (11 : ZMod 31051)^31050 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (31051-1) [2, 3, 3, 3, 5, 5, 23] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_23 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 23 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 31051)^15525 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 31051)^10350 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 31051)^6210 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 31051)^1350 ≠ 1
      reduce_mod_char; decide


theorem prime_6841 : Nat.Prime 6841 := by
  apply lucas_primality 6841 (22 : ZMod 6841)
  · change (22 : ZMod 6841)^6840 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6841-1) [2, 2, 2, 3, 3, 5, 19] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_19 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 19 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (22 : ZMod 6841)^3420 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 6841)^2280 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 6841)^1368 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 6841)^360 ≠ 1
      reduce_mod_char; decide


theorem prime_41812193 : Nat.Prime 41812193 := by
  apply lucas_primality 41812193 (3 : ZMod 41812193)
  · change (3 : ZMod 41812193)^41812192 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (41812193-1) [2, 2, 2, 2, 2, 191, 6841] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_191 (Factorization.mul prime_6841 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 191 ∨ q = 6841 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 41812193)^20906096 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41812193)^218912 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 41812193)^6112 ≠ 1
      reduce_mod_char; decide


theorem prime_585370703 : Nat.Prime 585370703 := by
  apply lucas_primality 585370703 (5 : ZMod 585370703)
  · change (5 : ZMod 585370703)^585370702 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (585370703-1) [2, 7, 41812193] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_41812193 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 41812193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 585370703)^292685351 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 585370703)^83624386 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 585370703)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_254468839783943 : Nat.Prime 254468839783943 := by
  apply lucas_primality 254468839783943 (5 : ZMod 254468839783943)
  · change (5 : ZMod 254468839783943)^254468839783942 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (254468839783943-1) [2, 7, 31051, 585370703] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_31051 (Factorization.mul prime_585370703 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 31051 ∨ q = 585370703 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 254468839783943)^127234419891971 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 254468839783943)^36352691397706 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 254468839783943)^8195189842 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 254468839783943)^434714 ≠ 1
      reduce_mod_char; decide


theorem prime_40791035404503294267593 : Nat.Prime 40791035404503294267593 := by
  apply lucas_primality 40791035404503294267593 (3 : ZMod 40791035404503294267593)
  · change (3 : ZMod 40791035404503294267593)^40791035404503294267592 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (40791035404503294267593-1) [2, 2, 2, 19, 1054597, 254468839783943] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_1054597 (Factorization.mul prime_254468839783943 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 1054597 ∨ q = 254468839783943 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 40791035404503294267593)^20395517702251647133796 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 40791035404503294267593)^2146896600237015487768 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 40791035404503294267593)^38679263647159336 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 40791035404503294267593)^160298744 ≠ 1
      reduce_mod_char; decide


theorem state_473 : Certified 8012524811598861438716 56087673681192029553215 :=
  skip_cert (n := 8012524811598861438706) (x := 56087673681192029553225) (t := 10) state_472 (by decide) (by decide) (Factorization.mul prime_11 (Factorization.mul prime_40791035404503294267593 Factorization.one)) (by decide)

theorem state_474 : Certified 8012524811598861438717 56087673681192029553204 :=
  jump_cert (n := 8012524811598861438716) (x := 56087673681192029553215) state_473 (by decide) (by decide) (by decide)

theorem state_475 : Certified 8012524811598861438718 56087673681192029553201 :=
  jump_cert (n := 8012524811598861438717) (x := 56087673681192029553204) state_474 (by decide) (by decide) (by decide)

theorem prime_19709 : Nat.Prime 19709 := by
  apply lucas_primality 19709 (2 : ZMod 19709)
  · change (2 : ZMod 19709)^19708 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19709-1) [2, 2, 13, 379] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_379 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 379 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 19709)^9854 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19709)^1516 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19709)^52 ≠ 1
      reduce_mod_char; decide


theorem prime_39419 : Nat.Prime 39419 := by
  apply lucas_primality 39419 (2 : ZMod 39419)
  · change (2 : ZMod 39419)^39418 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (39419-1) [2, 19709] := (Factorization.mul prime_2 (Factorization.mul prime_19709 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19709 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 39419)^19709 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 39419)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_78839 : Nat.Prime 78839 := by
  apply lucas_primality 78839 (13 : ZMod 78839)
  · change (13 : ZMod 78839)^78838 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (78839-1) [2, 39419] := (Factorization.mul prime_2 (Factorization.mul prime_39419 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 39419 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (13 : ZMod 78839)^39419 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 78839)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_157679 : Nat.Prime 157679 := by
  apply lucas_primality 157679 (7 : ZMod 157679)
  · change (7 : ZMod 157679)^157678 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (157679-1) [2, 78839] := (Factorization.mul prime_2 (Factorization.mul prime_78839 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 78839 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (7 : ZMod 157679)^78839 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 157679)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_643 : Nat.Prime 643 := by norm_num

theorem prime_61729 : Nat.Prime 61729 := by
  apply lucas_primality 61729 (7 : ZMod 61729)
  · change (7 : ZMod 61729)^61728 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (61729-1) [2, 2, 2, 2, 2, 3, 643] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_643 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 643 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 61729)^30864 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 61729)^20576 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 61729)^96 ≠ 1
      reduce_mod_char; decide


theorem prime_11047 : Nat.Prime 11047 := by
  apply lucas_primality 11047 (3 : ZMod 11047)
  · change (3 : ZMod 11047)^11046 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11047-1) [2, 3, 7, 263] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_263 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 263 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 11047)^5523 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11047)^3682 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11047)^1578 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 11047)^42 ≠ 1
      reduce_mod_char; decide


theorem prime_265129 : Nat.Prime 265129 := by
  apply lucas_primality 265129 (11 : ZMod 265129)
  · change (11 : ZMod 265129)^265128 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (265129-1) [2, 2, 2, 3, 11047] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11047 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11047 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (11 : ZMod 265129)^132564 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 265129)^88376 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 265129)^24 ≠ 1
      reduce_mod_char; decide


theorem prime_11135419 : Nat.Prime 11135419 := by
  apply lucas_primality 11135419 (2 : ZMod 11135419)
  · change (2 : ZMod 11135419)^11135418 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11135419-1) [2, 3, 7, 265129] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_265129 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 265129 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 11135419)^5567709 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11135419)^3711806 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11135419)^1590774 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11135419)^42 ≠ 1
      reduce_mod_char; decide


theorem prime_4124269676707 : Nat.Prime 4124269676707 := by
  apply lucas_primality 4124269676707 (5 : ZMod 4124269676707)
  · change (5 : ZMod 4124269676707)^4124269676706 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4124269676707-1) [2, 3, 61729, 11135419] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_61729 (Factorization.mul prime_11135419 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 61729 ∨ q = 11135419 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 4124269676707)^2062134838353 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4124269676707)^1374756558902 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4124269676707)^66812514 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4124269676707)^370374 ≠ 1
      reduce_mod_char; decide


theorem prime_13006214367069661061 : Nat.Prime 13006214367069661061 := by
  apply lucas_primality 13006214367069661061 (2 : ZMod 13006214367069661061)
  · change (2 : ZMod 13006214367069661061)^13006214367069661060 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13006214367069661061-1) [2, 2, 5, 157679, 4124269676707] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_157679 (Factorization.mul prime_4124269676707 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 157679 ∨ q = 4124269676707 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 13006214367069661061)^6503107183534830530 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13006214367069661061)^2601242873413932212 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13006214367069661061)^82485393534140 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 13006214367069661061)^3153580 ≠ 1
      reduce_mod_char; decide


theorem prime_34499 : Nat.Prime 34499 := by
  apply lucas_primality 34499 (2 : ZMod 34499)
  · change (2 : ZMod 34499)^34498 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (34499-1) [2, 47, 367] := (Factorization.mul prime_2 (Factorization.mul prime_47 (Factorization.mul prime_367 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 47 ∨ q = 367 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 34499)^17249 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 34499)^734 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 34499)^94 ≠ 1
      reduce_mod_char; decide


theorem state_476 : Certified 8012524811598861464549 56087673681192029527370 :=
  skip_cert (n := 8012524811598861438718) (x := 56087673681192029553201) (t := 25831) state_475 (by decide) (by decide) (Factorization.mul prime_34499 (Factorization.mul prime_13006214367069661061 Factorization.one)) (by decide)

theorem state_477 : Certified 8012524811598861464550 56087673681192029492871 :=
  jump_cert (n := 8012524811598861464549) (x := 56087673681192029527370) state_476 (by decide) (by decide) (by decide)

theorem state_478 : Certified 8012524811598861464551 56087673681192029492868 :=
  jump_cert (n := 8012524811598861464550) (x := 56087673681192029492871) state_477 (by decide) (by decide) (by decide)

theorem prime_3847 : Nat.Prime 3847 := by norm_num

theorem prime_115397951197 : Nat.Prime 115397951197 := by
  apply lucas_primality 115397951197 (5 : ZMod 115397951197)
  · change (5 : ZMod 115397951197)^115397951196 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (115397951197-1) [2, 2, 3, 11, 11, 73, 283, 3847] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_73 (Factorization.mul prime_283 (Factorization.mul prime_3847 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 73 ∨ q = 283 ∨ q = 3847 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 115397951197)^57698975598 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 115397951197)^38465983732 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 115397951197)^10490722836 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 115397951197)^1580793852 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 115397951197)^407766612 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 115397951197)^29996868 ≠ 1
      reduce_mod_char; decide


theorem prime_1097 : Nat.Prime 1097 := by norm_num

theorem prime_23854576549 : Nat.Prime 23854576549 := by
  apply lucas_primality 23854576549 (7 : ZMod 23854576549)
  · change (7 : ZMod 23854576549)^23854576548 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (23854576549-1) [2, 2, 3, 11, 257, 641, 1097] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_257 (Factorization.mul prime_641 (Factorization.mul prime_1097 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 257 ∨ q = 641 ∨ q = 1097 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (7 : ZMod 23854576549)^11927288274 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 23854576549)^7951525516 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 23854576549)^2168597868 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 23854576549)^92819364 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 23854576549)^37214628 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 23854576549)^21745284 ≠ 1
      reduce_mod_char; decide


theorem state_479 : Certified 8012524811598861464563 56087673681192029492856 :=
  skip_cert (n := 8012524811598861464551) (x := 56087673681192029492868) (t := 12) state_478 (by decide) (by decide) (Factorization.mul prime_163 (Factorization.mul prime_23854576549 (Factorization.mul prime_115397951197 Factorization.one))) (by decide)

theorem state_480 : Certified 8012524811598861464564 56087673681192029492693 :=
  jump_cert (n := 8012524811598861464563) (x := 56087673681192029492856) state_479 (by decide) (by decide) (by decide)

theorem prime_4721 : Nat.Prime 4721 := by norm_num

theorem prime_19742911 : Nat.Prime 19742911 := by
  apply lucas_primality 19742911 (3 : ZMod 19742911)
  · change (3 : ZMod 19742911)^19742910 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19742911-1) [2, 3, 5, 11, 29, 2063] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_29 (Factorization.mul prime_2063 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 29 ∨ q = 2063 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 19742911)^9871455 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19742911)^6580970 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19742911)^3948582 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19742911)^1794810 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19742911)^680790 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 19742911)^9570 ≠ 1
      reduce_mod_char; decide


theorem prime_45857491152853 : Nat.Prime 45857491152853 := by
  apply lucas_primality 45857491152853 (2 : ZMod 45857491152853)
  · change (2 : ZMod 45857491152853)^45857491152852 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (45857491152853-1) [2, 2, 3, 41, 4721, 19742911] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_41 (Factorization.mul prime_4721 (Factorization.mul prime_19742911 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 41 ∨ q = 4721 ∨ q = 19742911 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 45857491152853)^22928745576426 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45857491152853)^15285830384284 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45857491152853)^1118475393972 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45857491152853)^9713512212 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 45857491152853)^2322732 ≠ 1
      reduce_mod_char; decide


theorem prime_20174621 : Nat.Prime 20174621 := by
  apply lucas_primality 20174621 (2 : ZMod 20174621)
  · change (2 : ZMod 20174621)^20174620 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20174621-1) [2, 2, 5, 37, 137, 199] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_37 (Factorization.mul prime_137 (Factorization.mul prime_199 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 37 ∨ q = 137 ∨ q = 199 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 20174621)^10087310 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20174621)^4034924 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20174621)^545260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20174621)^147260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 20174621)^101380 ≠ 1
      reduce_mod_char; decide


theorem state_481 : Certified 8012524811598861464567 56087673681192029492690 :=
  skip_cert (n := 8012524811598861464564) (x := 56087673681192029492693) (t := 3) state_480 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_97 (Factorization.mul prime_20174621 (Factorization.mul prime_45857491152853 Factorization.one)))) (by decide)

theorem state_482 : Certified 8012524811598861464568 56087673681192029492685 :=
  jump_cert (n := 8012524811598861464567) (x := 56087673681192029492690) state_481 (by decide) (by decide) (by decide)

theorem state_483 : Certified 8012524811598861464569 56087673681192029492682 :=
  jump_cert (n := 8012524811598861464568) (x := 56087673681192029492685) state_482 (by decide) (by decide) (by decide)

theorem prime_75602489 : Nat.Prime 75602489 := by
  apply lucas_primality 75602489 (3 : ZMod 75602489)
  · change (3 : ZMod 75602489)^75602488 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (75602489-1) [2, 2, 2, 13, 13, 199, 281] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_13 (Factorization.mul prime_199 (Factorization.mul prime_281 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 199 ∨ q = 281 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 75602489)^37801244 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75602489)^5815576 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75602489)^379912 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 75602489)^269048 ≠ 1
      reduce_mod_char; decide


theorem prime_7057 : Nat.Prime 7057 := by
  apply lucas_primality 7057 (5 : ZMod 7057)
  · change (5 : ZMod 7057)^7056 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7057-1) [2, 2, 2, 2, 3, 3, 7, 7] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_7 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 7057)^3528 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7057)^2352 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 7057)^1008 ≠ 1
      reduce_mod_char; decide


theorem prime_1151 : Nat.Prime 1151 := by norm_num

theorem prime_9209 : Nat.Prime 9209 := by
  apply lucas_primality 9209 (3 : ZMod 9209)
  · change (3 : ZMod 9209)^9208 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9209-1) [2, 2, 2, 1151] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_1151 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1151 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 9209)^4604 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 9209)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_909830783 : Nat.Prime 909830783 := by
  apply lucas_primality 909830783 (5 : ZMod 909830783)
  · change (5 : ZMod 909830783)^909830782 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (909830783-1) [2, 7, 7057, 9209] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_7057 (Factorization.mul prime_9209 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 7057 ∨ q = 9209 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 909830783)^454915391 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 909830783)^129975826 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 909830783)^128926 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 909830783)^98798 ≠ 1
      reduce_mod_char; decide


theorem prime_10917969397 : Nat.Prime 10917969397 := by
  apply lucas_primality 10917969397 (2 : ZMod 10917969397)
  · change (2 : ZMod 10917969397)^10917969396 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (10917969397-1) [2, 2, 3, 909830783] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_909830783 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 909830783 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 10917969397)^5458984698 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 10917969397)^3639323132 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 10917969397)^12 ≠ 1
      reduce_mod_char; decide


theorem prime_247627698371708739901 : Nat.Prime 247627698371708739901 := by
  apply lucas_primality 247627698371708739901 (10 : ZMod 247627698371708739901)
  · change (10 : ZMod 247627698371708739901)^247627698371708739900 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (247627698371708739901-1) [2, 2, 3, 5, 5, 75602489, 10917969397] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_75602489 (Factorization.mul prime_10917969397 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 75602489 ∨ q = 10917969397 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 247627698371708739901)^123813849185854369950 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 247627698371708739901)^82542566123902913300 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 247627698371708739901)^49525539674341747980 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 247627698371708739901)^3275390819100 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 247627698371708739901)^22680746700 ≠ 1
      reduce_mod_char; decide


theorem prime_2971532380460504878813 : Nat.Prime 2971532380460504878813 := by
  apply lucas_primality 2971532380460504878813 (2 : ZMod 2971532380460504878813)
  · change (2 : ZMod 2971532380460504878813)^2971532380460504878812 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2971532380460504878813-1) [2, 2, 3, 247627698371708739901] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_247627698371708739901 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 247627698371708739901 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 2971532380460504878813)^1485766190230252439406 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2971532380460504878813)^990510793486834959604 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2971532380460504878813)^12 ≠ 1
      reduce_mod_char; decide


theorem state_484 : Certified 8012524811598861464578 56087673681192029492673 :=
  skip_cert (n := 8012524811598861464569) (x := 56087673681192029492682) (t := 9) state_483 (by decide) (by decide) (Factorization.mul prime_151 (Factorization.mul prime_2971532380460504878813 Factorization.one)) (by decide)

theorem state_485 : Certified 8012524811598861464579 56087673681192029492522 :=
  jump_cert (n := 8012524811598861464578) (x := 56087673681192029492673) state_484 (by decide) (by decide) (by decide)

theorem prime_6563 : Nat.Prime 6563 := by
  apply lucas_primality 6563 (5 : ZMod 6563)
  · change (5 : ZMod 6563)^6562 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6563-1) [2, 17, 193] := (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_193 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 6563)^3281 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6563)^386 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6563)^34 ≠ 1
      reduce_mod_char; decide


theorem prime_13127 : Nat.Prime 13127 := by
  apply lucas_primality 13127 (5 : ZMod 13127)
  · change (5 : ZMod 13127)^13126 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13127-1) [2, 6563] := (Factorization.mul prime_2 (Factorization.mul prime_6563 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 6563 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (5 : ZMod 13127)^6563 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 13127)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_31081 : Nat.Prime 31081 := by
  apply lucas_primality 31081 (13 : ZMod 31081)
  · change (13 : ZMod 31081)^31080 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (31081-1) [2, 2, 2, 3, 5, 7, 37] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_37 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 37 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 31081)^15540 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31081)^10360 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31081)^6216 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31081)^4440 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 31081)^840 ≠ 1
      reduce_mod_char; decide


theorem prime_559459 : Nat.Prime 559459 := by
  apply lucas_primality 559459 (2 : ZMod 559459)
  · change (2 : ZMod 559459)^559458 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (559459-1) [2, 3, 3, 31081] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_31081 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31081 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 559459)^279729 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 559459)^186486 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 559459)^18 ≠ 1
      reduce_mod_char; decide


theorem prime_76906559564297 : Nat.Prime 76906559564297 := by
  apply lucas_primality 76906559564297 (3 : ZMod 76906559564297)
  · change (3 : ZMod 76906559564297)^76906559564296 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (76906559564297-1) [2, 2, 2, 7, 11, 17, 13127, 559459] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_11 (Factorization.mul prime_17 (Factorization.mul prime_13127 (Factorization.mul prime_559459 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 11 ∨ q = 17 ∨ q = 13127 ∨ q = 559459 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 76906559564297)^38453279782148 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76906559564297)^10986651366328 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76906559564297)^6991505414936 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76906559564297)^4523915268488 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76906559564297)^5858654648 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 76906559564297)^137465944 ≠ 1
      reduce_mod_char; decide


theorem prime_15651100123810953877 : Nat.Prime 15651100123810953877 := by
  apply lucas_primality 15651100123810953877 (6 : ZMod 15651100123810953877)
  · change (6 : ZMod 15651100123810953877)^15651100123810953876 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15651100123810953877-1) [2, 2, 3, 3, 5653, 76906559564297] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5653 (Factorization.mul prime_76906559564297 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5653 ∨ q = 76906559564297 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 15651100123810953877)^7825550061905476938 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 15651100123810953877)^5217033374603651292 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 15651100123810953877)^2768636144314692 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 15651100123810953877)^203508 ≠ 1
      reduce_mod_char; decide


theorem prime_2389 : Nat.Prime 2389 := by norm_num

theorem prime_28669 : Nat.Prime 28669 := by
  apply lucas_primality 28669 (6 : ZMod 28669)
  · change (6 : ZMod 28669)^28668 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (28669-1) [2, 2, 3, 2389] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2389 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2389 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (6 : ZMod 28669)^14334 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 28669)^9556 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 28669)^12 ≠ 1
      reduce_mod_char; decide


theorem state_486 : Certified 8012524811598861473562 56087673681192029483539 :=
  skip_cert (n := 8012524811598861464579) (x := 56087673681192029492522) (t := 8983) state_485 (by decide) (by decide) (Factorization.mul prime_28669 (Factorization.mul prime_15651100123810953877 Factorization.one)) (by decide)

theorem state_487 : Certified 8012524811598861473563 56087673681192029454870 :=
  jump_cert (n := 8012524811598861473562) (x := 56087673681192029483539) state_486 (by decide) (by decide) (by decide)

theorem prime_414731 : Nat.Prime 414731 := by
  apply lucas_primality 414731 (2 : ZMod 414731)
  · change (2 : ZMod 414731)^414730 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (414731-1) [2, 5, 67, 619] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_67 (Factorization.mul prime_619 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 67 ∨ q = 619 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 414731)^207365 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 414731)^82946 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 414731)^6190 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 414731)^670 ≠ 1
      reduce_mod_char; decide


theorem prime_4976773 : Nat.Prime 4976773 := by
  apply lucas_primality 4976773 (2 : ZMod 4976773)
  · change (2 : ZMod 4976773)^4976772 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4976773-1) [2, 2, 3, 414731] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_414731 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 414731 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 4976773)^2488386 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4976773)^1658924 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4976773)^12 ≠ 1
      reduce_mod_char; decide


theorem prime_135829 : Nat.Prime 135829 := by
  apply lucas_primality 135829 (6 : ZMod 135829)
  · change (6 : ZMod 135829)^135828 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (135829-1) [2, 2, 3, 3, 7, 7, 7, 11] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_11 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 11 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 135829)^67914 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 135829)^45276 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 135829)^19404 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 135829)^12348 ≠ 1
      reduce_mod_char; decide


theorem prime_4917281459 : Nat.Prime 4917281459 := by
  apply lucas_primality 4917281459 (2 : ZMod 4917281459)
  · change (2 : ZMod 4917281459)^4917281458 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4917281459-1) [2, 23, 787, 135829] := (Factorization.mul prime_2 (Factorization.mul prime_23 (Factorization.mul prime_787 (Factorization.mul prime_135829 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 23 ∨ q = 787 ∨ q = 135829 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 4917281459)^2458640729 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4917281459)^213794846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4917281459)^6248134 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 4917281459)^36202 ≠ 1
      reduce_mod_char; decide


theorem prime_9834562919 : Nat.Prime 9834562919 := by
  apply lucas_primality 9834562919 (11 : ZMod 9834562919)
  · change (11 : ZMod 9834562919)^9834562918 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9834562919-1) [2, 4917281459] := (Factorization.mul prime_2 (Factorization.mul prime_4917281459 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 4917281459 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (11 : ZMod 9834562919)^4917281459 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 9834562919)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_432720768437 : Nat.Prime 432720768437 := by
  apply lucas_primality 432720768437 (2 : ZMod 432720768437)
  · change (2 : ZMod 432720768437)^432720768436 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (432720768437-1) [2, 2, 11, 9834562919] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_9834562919 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 9834562919 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 432720768437)^216360384218 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 432720768437)^39338251676 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 432720768437)^44 ≠ 1
      reduce_mod_char; decide


theorem prime_81835015402067524439 : Nat.Prime 81835015402067524439 := by
  apply lucas_primality 81835015402067524439 (13 : ZMod 81835015402067524439)
  · change (13 : ZMod 81835015402067524439)^81835015402067524438 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (81835015402067524439-1) [2, 19, 4976773, 432720768437] := (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_4976773 (Factorization.mul prime_432720768437 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 4976773 ∨ q = 432720768437 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (13 : ZMod 81835015402067524439)^40917507701033762219 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 81835015402067524439)^4307106073793027602 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 81835015402067524439)^16443389200606 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 81835015402067524439)^189117374 ≠ 1
      reduce_mod_char; decide


theorem prime_2741 : Nat.Prime 2741 := by norm_num

theorem prime_5483 : Nat.Prime 5483 := by
  apply lucas_primality 5483 (2 : ZMod 5483)
  · change (2 : ZMod 5483)^5482 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5483-1) [2, 2741] := (Factorization.mul prime_2 (Factorization.mul prime_2741 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 2741 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 5483)^2741 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5483)^2 ≠ 1
      reduce_mod_char; decide


theorem state_488 : Certified 8012524811598861475028 56087673681192029453405 :=
  skip_cert (n := 8012524811598861473563) (x := 56087673681192029454870) (t := 1465) state_487 (by decide) (by decide) (Factorization.mul prime_5483 (Factorization.mul prime_81835015402067524439 Factorization.one)) (by decide)

theorem state_489 : Certified 8012524811598861475029 56087673681192029447922 :=
  jump_cert (n := 8012524811598861475028) (x := 56087673681192029453405) state_488 (by decide) (by decide) (by decide)

theorem state_490 : Certified 8012524811598861475030 56087673681192029447919 :=
  jump_cert (n := 8012524811598861475029) (x := 56087673681192029447922) state_489 (by decide) (by decide) (by decide)

theorem prime_11903 : Nat.Prime 11903 := by
  apply lucas_primality 11903 (5 : ZMod 11903)
  · change (5 : ZMod 11903)^11902 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11903-1) [2, 11, 541] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_541 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 541 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 11903)^5951 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11903)^1082 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 11903)^22 ≠ 1
      reduce_mod_char; decide


theorem prime_3142393 : Nat.Prime 3142393 := by
  apply lucas_primality 3142393 (10 : ZMod 3142393)
  · change (10 : ZMod 3142393)^3142392 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3142393-1) [2, 2, 2, 3, 11, 11903] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_11903 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 11903 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 3142393)^1571196 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 3142393)^1047464 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 3142393)^285672 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 3142393)^264 ≠ 1
      reduce_mod_char; decide


theorem prime_5797013797154191 : Nat.Prime 5797013797154191 := by
  apply lucas_primality 5797013797154191 (3 : ZMod 5797013797154191)
  · change (3 : ZMod 5797013797154191)^5797013797154190 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5797013797154191-1) [2, 3, 5, 13, 31, 53, 2879, 3142393] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_31 (Factorization.mul prime_53 (Factorization.mul prime_2879 (Factorization.mul prime_3142393 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 31 ∨ q = 53 ∨ q = 2879 ∨ q = 3142393 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 5797013797154191)^2898506898577095 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5797013797154191)^1932337932384730 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5797013797154191)^1159402759430838 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5797013797154191)^445924138242630 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5797013797154191)^187000445069490 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5797013797154191)^109377618814230 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5797013797154191)^2013551162610 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 5797013797154191)^1844776830 ≠ 1
      reduce_mod_char; decide


theorem prime_55477422038765607871 : Nat.Prime 55477422038765607871 := by
  apply lucas_primality 55477422038765607871 (15 : ZMod 55477422038765607871)
  · change (15 : ZMod 55477422038765607871)^55477422038765607870 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (55477422038765607871-1) [2, 3, 5, 11, 29, 5797013797154191] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_29 (Factorization.mul prime_5797013797154191 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 29 ∨ q = 5797013797154191 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (15 : ZMod 55477422038765607871)^27738711019382803935 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 55477422038765607871)^18492474012921869290 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 55477422038765607871)^11095484407753121574 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 55477422038765607871)^5043402003524146170 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 55477422038765607871)^1913014553060883030 ≠ 1
      reduce_mod_char; decide
    · change (15 : ZMod 55477422038765607871)^9570 ≠ 1
      reduce_mod_char; decide


theorem prime_448701389449536236460649 : Nat.Prime 448701389449536236460649 := by
  apply lucas_primality 448701389449536236460649 (7 : ZMod 448701389449536236460649)
  · change (7 : ZMod 448701389449536236460649)^448701389449536236460648 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (448701389449536236460649-1) [2, 2, 2, 3, 337, 55477422038765607871] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_337 (Factorization.mul prime_55477422038765607871 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 337 ∨ q = 55477422038765607871 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 448701389449536236460649)^224350694724768118230324 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 448701389449536236460649)^149567129816512078820216 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 448701389449536236460649)^1331458128930374588904 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 448701389449536236460649)^8088 ≠ 1
      reduce_mod_char; decide


theorem state_491 : Certified 64100198492790890922949 0 :=
  skip_cert (n := 8012524811598861475030) (x := 56087673681192029447919) (t := 56087673681192029447919) state_490 (by decide) (by decide) (Factorization.mul prime_448701389449536236460649 Factorization.one) (by decide)

theorem state_492 : Certified 64100198492790890922950 448701389449536236460649 :=
  restart_cert (n := 64100198492790890922949) state_491 (by decide) (fun _ => prime_448701389449536236460649)

theorem prime_20947 : Nat.Prime 20947 := by
  apply lucas_primality 20947 (3 : ZMod 20947)
  · change (3 : ZMod 20947)^20946 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20947-1) [2, 3, 3491] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3491 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 3491 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 20947)^10473 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20947)^6982 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 20947)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_21799 : Nat.Prime 21799 := by
  apply lucas_primality 21799 (7 : ZMod 21799)
  · change (7 : ZMod 21799)^21798 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (21799-1) [2, 3, 3, 7, 173] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_173 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 173 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 21799)^10899 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 21799)^7266 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 21799)^3114 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 21799)^126 ≠ 1
      reduce_mod_char; decide


theorem prime_12960509 : Nat.Prime 12960509 := by
  apply lucas_primality 12960509 (2 : ZMod 12960509)
  · change (2 : ZMod 12960509)^12960508 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12960509-1) [2, 2, 11, 19, 37, 419] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_19 (Factorization.mul prime_37 (Factorization.mul prime_419 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 19 ∨ q = 37 ∨ q = 419 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 12960509)^6480254 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12960509)^1178228 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12960509)^682132 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12960509)^350284 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 12960509)^30932 ≠ 1
      reduce_mod_char; decide


theorem prime_2260209085529 : Nat.Prime 2260209085529 := by
  apply lucas_primality 2260209085529 (3 : ZMod 2260209085529)
  · change (3 : ZMod 2260209085529)^2260209085528 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2260209085529-1) [2, 2, 2, 21799, 12960509] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_21799 (Factorization.mul prime_12960509 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 21799 ∨ q = 12960509 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 2260209085529)^1130104542764 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2260209085529)^103684072 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 2260209085529)^174392 ≠ 1
      reduce_mod_char; decide


theorem prime_23682470798172863 : Nat.Prime 23682470798172863 := by
  apply lucas_primality 23682470798172863 (10 : ZMod 23682470798172863)
  · change (10 : ZMod 23682470798172863)^23682470798172862 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (23682470798172863-1) [2, 13, 13, 31, 2260209085529] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_13 (Factorization.mul prime_31 (Factorization.mul prime_2260209085529 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 31 ∨ q = 2260209085529 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 23682470798172863)^11841235399086431 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 23682470798172863)^1821728522936374 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 23682470798172863)^763950670908802 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 23682470798172863)^10478 ≠ 1
      reduce_mod_char; decide


theorem prime_5952920589711923535133 : Nat.Prime 5952920589711923535133 := by
  apply lucas_primality 5952920589711923535133 (2 : ZMod 5952920589711923535133)
  · change (2 : ZMod 5952920589711923535133)^5952920589711923535132 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5952920589711923535133-1) [2, 2, 3, 20947, 23682470798172863] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_20947 (Factorization.mul prime_23682470798172863 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 20947 ∨ q = 23682470798172863 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 5952920589711923535133)^2976460294855961767566 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5952920589711923535133)^1984306863237307845044 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5952920589711923535133)^284189649578074356 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5952920589711923535133)^251364 ≠ 1
      reduce_mod_char; decide


theorem state_493 : Certified 64100198492790890922951 448701389449536236460648 :=
  skip_cert (n := 64100198492790890922950) (x := 448701389449536236460649) (t := 1) state_492 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_67 (Factorization.mul prime_5952920589711923535133 Factorization.one)))) (by decide)

theorem state_494 : Certified 64100198492790890922952 448701389449536236460645 :=
  jump_cert (n := 64100198492790890922951) (x := 448701389449536236460648) state_493 (by decide) (by decide) (by decide)

theorem state_495 : Certified 64100198492790890922953 448701389449536236460640 :=
  jump_cert (n := 64100198492790890922952) (x := 448701389449536236460645) state_494 (by decide) (by decide) (by decide)

theorem prime_342071 : Nat.Prime 342071 := by
  apply lucas_primality 342071 (7 : ZMod 342071)
  · change (7 : ZMod 342071)^342070 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (342071-1) [2, 5, 79, 433] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_79 (Factorization.mul prime_433 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 79 ∨ q = 433 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 342071)^171035 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 342071)^68414 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 342071)^4330 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 342071)^790 ≠ 1
      reduce_mod_char; decide


theorem prime_26501 : Nat.Prime 26501 := by
  apply lucas_primality 26501 (2 : ZMod 26501)
  · change (2 : ZMod 26501)^26500 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (26501-1) [2, 2, 5, 5, 5, 53] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_53 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 53 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 26501)^13250 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 26501)^5300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 26501)^500 ≠ 1
      reduce_mod_char; decide


theorem prime_259974811 : Nat.Prime 259974811 := by
  apply lucas_primality 259974811 (13 : ZMod 259974811)
  · change (13 : ZMod 259974811)^259974810 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (259974811-1) [2, 3, 3, 5, 109, 26501] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_109 (Factorization.mul prime_26501 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 109 ∨ q = 26501 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (13 : ZMod 259974811)^129987405 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 259974811)^86658270 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 259974811)^51994962 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 259974811)^2385090 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 259974811)^9810 ≠ 1
      reduce_mod_char; decide


theorem prime_1559848867 : Nat.Prime 1559848867 := by
  apply lucas_primality 1559848867 (3 : ZMod 1559848867)
  · change (3 : ZMod 1559848867)^1559848866 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1559848867-1) [2, 3, 259974811] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_259974811 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 259974811 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 1559848867)^779924433 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1559848867)^519949622 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 1559848867)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_14416108897977067838093 : Nat.Prime 14416108897977067838093 := by
  apply lucas_primality 14416108897977067838093 (2 : ZMod 14416108897977067838093)
  · change (2 : ZMod 14416108897977067838093)^14416108897977067838092 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14416108897977067838093-1) [2, 2, 173, 39043, 342071, 1559848867] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_173 (Factorization.mul prime_39043 (Factorization.mul prime_342071 (Factorization.mul prime_1559848867 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 173 ∨ q = 39043 ∨ q = 342071 ∨ q = 1559848867 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 14416108897977067838093)^7208054448988533919046 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14416108897977067838093)^83330109236861663804 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14416108897977067838093)^369236710754221444 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14416108897977067838093)^42143616085482452 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14416108897977067838093)^9241990812676 ≠ 1
      reduce_mod_char; decide


theorem state_496 : Certified 64100198492790890922954 448701389449536236460639 :=
  skip_cert (n := 64100198492790890922953) (x := 448701389449536236460640) (t := 1) state_495 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_83 (Factorization.mul prime_14416108897977067838093 Factorization.one))) (by decide)

theorem state_497 : Certified 64100198492790890922955 448701389449536236460636 :=
  jump_cert (n := 64100198492790890922954) (x := 448701389449536236460639) state_496 (by decide) (by decide) (by decide)

theorem prime_117731 : Nat.Prime 117731 := by
  apply lucas_primality 117731 (2 : ZMod 117731)
  · change (2 : ZMod 117731)^117730 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (117731-1) [2, 5, 61, 193] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_61 (Factorization.mul prime_193 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 61 ∨ q = 193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 117731)^58865 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 117731)^23546 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 117731)^1930 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 117731)^610 ≠ 1
      reduce_mod_char; decide


theorem prime_3517 : Nat.Prime 3517 := by norm_num

theorem prime_6336086521 : Nat.Prime 6336086521 := by
  apply lucas_primality 6336086521 (23 : ZMod 6336086521)
  · change (23 : ZMod 6336086521)^6336086520 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6336086521-1) [2, 2, 2, 3, 5, 3517, 15013] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_3517 (Factorization.mul prime_15013 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 3517 ∨ q = 15013 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (23 : ZMod 6336086521)^3168043260 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 6336086521)^2112028840 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 6336086521)^1267217304 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 6336086521)^1801560 ≠ 1
      reduce_mod_char; decide
    · change (23 : ZMod 6336086521)^422040 ≠ 1
      reduce_mod_char; decide


theorem prime_139393903463 : Nat.Prime 139393903463 := by
  apply lucas_primality 139393903463 (5 : ZMod 139393903463)
  · change (5 : ZMod 139393903463)^139393903462 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (139393903463-1) [2, 11, 6336086521] := (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_6336086521 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 6336086521 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 139393903463)^69696951731 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 139393903463)^12672173042 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 139393903463)^22 ≠ 1
      reduce_mod_char; decide


theorem prime_821587667010923 : Nat.Prime 821587667010923 := by
  apply lucas_primality 821587667010923 (2 : ZMod 821587667010923)
  · change (2 : ZMod 821587667010923)^821587667010922 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (821587667010923-1) [2, 7, 421, 139393903463] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_421 (Factorization.mul prime_139393903463 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 421 ∨ q = 139393903463 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 821587667010923)^410793833505461 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 821587667010923)^117369666715846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 821587667010923)^1951514648482 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 821587667010923)^5894 ≠ 1
      reduce_mod_char; decide


theorem state_498 : Certified 64100198492790890922962 448701389449536236460629 :=
  skip_cert (n := 64100198492790890922955) (x := 448701389449536236460636) (t := 7) state_497 (by decide) (by decide) (Factorization.mul prime_17 (Factorization.mul prime_37 (Factorization.mul prime_59 (Factorization.mul prime_117731 (Factorization.mul prime_821587667010923 Factorization.one))))) (by decide)

theorem state_499 : Certified 64100198492790890922963 448701389449536236460592 :=
  jump_cert (n := 64100198492790890922962) (x := 448701389449536236460629) state_498 (by decide) (by decide) (by decide)

theorem prime_129953 : Nat.Prime 129953 := by
  apply lucas_primality 129953 (3 : ZMod 129953)
  · change (3 : ZMod 129953)^129952 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (129953-1) [2, 2, 2, 2, 2, 31, 131] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_31 (Factorization.mul prime_131 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 31 ∨ q = 131 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 129953)^64976 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 129953)^4192 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 129953)^992 ≠ 1
      reduce_mod_char; decide


theorem prime_259907 : Nat.Prime 259907 := by
  apply lucas_primality 259907 (2 : ZMod 259907)
  · change (2 : ZMod 259907)^259906 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (259907-1) [2, 129953] := (Factorization.mul prime_2 (Factorization.mul prime_129953 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 129953 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 259907)^129953 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 259907)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_11435909 : Nat.Prime 11435909 := by
  apply lucas_primality 11435909 (2 : ZMod 11435909)
  · change (2 : ZMod 11435909)^11435908 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11435909-1) [2, 2, 11, 259907] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_259907 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 259907 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 11435909)^5717954 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11435909)^1039628 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11435909)^44 ≠ 1
      reduce_mod_char; decide


theorem prime_7919 : Nat.Prime 7919 := by
  apply lucas_primality 7919 (7 : ZMod 7919)
  · change (7 : ZMod 7919)^7918 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7919-1) [2, 37, 107] := (Factorization.mul prime_2 (Factorization.mul prime_37 (Factorization.mul prime_107 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 37 ∨ q = 107 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 7919)^3959 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 7919)^214 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 7919)^74 ≠ 1
      reduce_mod_char; decide


theorem prime_44777 : Nat.Prime 44777 := by
  apply lucas_primality 44777 (3 : ZMod 44777)
  · change (3 : ZMod 44777)^44776 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (44777-1) [2, 2, 2, 29, 193] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_193 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 44777)^22388 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 44777)^1544 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 44777)^232 ≠ 1
      reduce_mod_char; decide


theorem prime_97866581389 : Nat.Prime 97866581389 := by
  apply lucas_primality 97866581389 (2 : ZMod 97866581389)
  · change (2 : ZMod 97866581389)^97866581388 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (97866581389-1) [2, 2, 3, 23, 7919, 44777] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_23 (Factorization.mul prime_7919 (Factorization.mul prime_44777 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 23 ∨ q = 7919 ∨ q = 44777 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 97866581389)^48933290694 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97866581389)^32622193796 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97866581389)^4255068756 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97866581389)^12358452 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 97866581389)^2185644 ≠ 1
      reduce_mod_char; decide


theorem prime_978665813891 : Nat.Prime 978665813891 := by
  apply lucas_primality 978665813891 (2 : ZMod 978665813891)
  · change (2 : ZMod 978665813891)^978665813890 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (978665813891-1) [2, 5, 97866581389] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_97866581389 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 97866581389 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 978665813891)^489332906945 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 978665813891)^195733162778 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 978665813891)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_44767732756273647677 : Nat.Prime 44767732756273647677 := by
  apply lucas_primality 44767732756273647677 (2 : ZMod 44767732756273647677)
  · change (2 : ZMod 44767732756273647677)^44767732756273647676 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (44767732756273647677-1) [2, 2, 11435909, 978665813891] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11435909 (Factorization.mul prime_978665813891 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11435909 ∨ q = 978665813891 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 44767732756273647677)^22383866378136823838 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 44767732756273647677)^3914663255564 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 44767732756273647677)^45743636 ≠ 1
      reduce_mod_char; decide


theorem state_500 : Certified 64100198492790890922999 448701389449536236460556 :=
  skip_cert (n := 64100198492790890922963) (x := 448701389449536236460592) (t := 36) state_499 (by decide) (by decide) (Factorization.mul prime_181 (Factorization.mul prime_443 (Factorization.mul prime_44767732756273647677 Factorization.one))) (by decide)

theorem state_501 : Certified 64100198492790890923000 448701389449536236460113 :=
  jump_cert (n := 64100198492790890922999) (x := 448701389449536236460556) state_500 (by decide) (by decide) (by decide)

theorem prime_3257 : Nat.Prime 3257 := by norm_num

theorem prime_36901 : Nat.Prime 36901 := by
  apply lucas_primality 36901 (2 : ZMod 36901)
  · change (2 : ZMod 36901)^36900 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (36901-1) [2, 2, 3, 3, 5, 5, 41] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_41 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 41 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 36901)^18450 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36901)^12300 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36901)^7380 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 36901)^900 ≠ 1
      reduce_mod_char; decide


theorem prime_32325277 : Nat.Prime 32325277 := by
  apply lucas_primality 32325277 (2 : ZMod 32325277)
  · change (2 : ZMod 32325277)^32325276 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (32325277-1) [2, 2, 3, 73, 36901] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_73 (Factorization.mul prime_36901 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 73 ∨ q = 36901 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 32325277)^16162638 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 32325277)^10775092 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 32325277)^442812 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 32325277)^876 ≠ 1
      reduce_mod_char; decide


theorem prime_2957 : Nat.Prime 2957 := by norm_num

theorem prime_15887 : Nat.Prime 15887 := by
  apply lucas_primality 15887 (5 : ZMod 15887)
  · change (5 : ZMod 15887)^15886 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15887-1) [2, 13, 13, 47] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_13 (Factorization.mul prime_47 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 47 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 15887)^7943 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15887)^1222 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15887)^338 ≠ 1
      reduce_mod_char; decide


theorem prime_381289 : Nat.Prime 381289 := by
  apply lucas_primality 381289 (7 : ZMod 381289)
  · change (7 : ZMod 381289)^381288 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (381289-1) [2, 2, 2, 3, 15887] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_15887 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 15887 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 381289)^190644 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 381289)^127096 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 381289)^24 ≠ 1
      reduce_mod_char; decide


theorem prime_6764829439 : Nat.Prime 6764829439 := by
  apply lucas_primality 6764829439 (3 : ZMod 6764829439)
  · change (3 : ZMod 6764829439)^6764829438 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6764829439-1) [2, 3, 2957, 381289] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2957 (Factorization.mul prime_381289 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2957 ∨ q = 381289 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 6764829439)^3382414719 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6764829439)^2254943146 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6764829439)^2287734 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6764829439)^17742 ≠ 1
      reduce_mod_char; decide


theorem prime_67648294391 : Nat.Prime 67648294391 := by
  apply lucas_primality 67648294391 (13 : ZMod 67648294391)
  · change (13 : ZMod 67648294391)^67648294390 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (67648294391-1) [2, 5, 6764829439] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_6764829439 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 6764829439 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (13 : ZMod 67648294391)^33824147195 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 67648294391)^13529658878 ≠ 1
      reduce_mod_char; decide
    · change (13 : ZMod 67648294391)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_3788304485897 : Nat.Prime 3788304485897 := by
  apply lucas_primality 3788304485897 (3 : ZMod 3788304485897)
  · change (3 : ZMod 3788304485897)^3788304485896 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3788304485897-1) [2, 2, 2, 7, 67648294391] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_67648294391 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 67648294391 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 3788304485897)^1894152242948 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3788304485897)^541186355128 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 3788304485897)^56 ≠ 1
      reduce_mod_char; decide


theorem state_502 : Certified 64100198492790890923002 448701389449536236460111 :=
  skip_cert (n := 64100198492790890923000) (x := 448701389449536236460113) (t := 2) state_501 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3257 (Factorization.mul prime_32325277 (Factorization.mul prime_3788304485897 Factorization.one))))) (by decide)

theorem state_503 : Certified 64100198492790890923003 448701389449536236460102 :=
  jump_cert (n := 64100198492790890923002) (x := 448701389449536236460111) state_502 (by decide) (by decide) (by decide)

theorem prime_40974287 : Nat.Prime 40974287 := by
  apply lucas_primality 40974287 (5 : ZMod 40974287)
  · change (5 : ZMod 40974287)^40974286 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (40974287-1) [2, 101, 193, 1051] := (Factorization.mul prime_2 (Factorization.mul prime_101 (Factorization.mul prime_193 (Factorization.mul prime_1051 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 101 ∨ q = 193 ∨ q = 1051 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 40974287)^20487143 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 40974287)^405686 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 40974287)^212302 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 40974287)^38986 ≠ 1
      reduce_mod_char; decide


theorem prime_9178240289 : Nat.Prime 9178240289 := by
  apply lucas_primality 9178240289 (17 : ZMod 9178240289)
  · change (17 : ZMod 9178240289)^9178240288 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9178240289-1) [2, 2, 2, 2, 2, 7, 40974287] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_40974287 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 40974287 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (17 : ZMod 9178240289)^4589120144 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 9178240289)^1311177184 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 9178240289)^224 ≠ 1
      reduce_mod_char; decide


theorem prime_5892430265539 : Nat.Prime 5892430265539 := by
  apply lucas_primality 5892430265539 (2 : ZMod 5892430265539)
  · change (2 : ZMod 5892430265539)^5892430265538 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5892430265539-1) [2, 3, 107, 9178240289] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_107 (Factorization.mul prime_9178240289 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 107 ∨ q = 9178240289 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 5892430265539)^2946215132769 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5892430265539)^1964143421846 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5892430265539)^55069441734 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5892430265539)^642 ≠ 1
      reduce_mod_char; decide


theorem prime_12480167302411603 : Nat.Prime 12480167302411603 := by
  apply lucas_primality 12480167302411603 (5 : ZMod 12480167302411603)
  · change (5 : ZMod 12480167302411603)^12480167302411602 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12480167302411603-1) [2, 3, 353, 5892430265539] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_353 (Factorization.mul prime_5892430265539 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 353 ∨ q = 5892430265539 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 12480167302411603)^6240083651205801 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 12480167302411603)^4160055767470534 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 12480167302411603)^35354581593234 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 12480167302411603)^2118 ≠ 1
      reduce_mod_char; decide


theorem prime_163015945304100358387 : Nat.Prime 163015945304100358387 := by
  apply lucas_primality 163015945304100358387 (2 : ZMod 163015945304100358387)
  · change (2 : ZMod 163015945304100358387)^163015945304100358386 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (163015945304100358387-1) [2, 3, 7, 311, 12480167302411603] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_311 (Factorization.mul prime_12480167302411603 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 311 ∨ q = 12480167302411603 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 163015945304100358387)^81507972652050179193 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 163015945304100358387)^54338648434700119462 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 163015945304100358387)^23287992186300051198 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 163015945304100358387)^524167026701287326 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 163015945304100358387)^13062 ≠ 1
      reduce_mod_char; decide


theorem prime_3589611115596289891681741 : Nat.Prime 3589611115596289891681741 := by
  apply lucas_primality 3589611115596289891681741 (2 : ZMod 3589611115596289891681741)
  · change (2 : ZMod 3589611115596289891681741)^3589611115596289891681740 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (3589611115596289891681741-1) [2, 2, 3, 5, 367, 163015945304100358387] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_367 (Factorization.mul prime_163015945304100358387 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 367 ∨ q = 163015945304100358387 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 3589611115596289891681741)^1794805557798144945840870 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3589611115596289891681741)^1196537038532096630560580 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3589611115596289891681741)^717922223119257978336348 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3589611115596289891681741)^9780956718246021503220 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 3589611115596289891681741)^22020 ≠ 1
      reduce_mod_char; decide


theorem state_504 : Certified 512801587942327127383105 0 :=
  skip_cert (n := 64100198492790890923003) (x := 448701389449536236460102) (t := 448701389449536236460102) state_503 (by decide) (by decide) (Factorization.mul prime_3589611115596289891681741 Factorization.one) (by decide)

theorem state_505 : Certified 512801587942327127383106 3589611115596289891681741 :=
  restart_cert (n := 512801587942327127383105) state_504 (by decide) (fun _ => prime_3589611115596289891681741)

theorem prime_13669 : Nat.Prime 13669 := by
  apply lucas_primality 13669 (6 : ZMod 13669)
  · change (6 : ZMod 13669)^13668 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (13669-1) [2, 2, 3, 17, 67] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_67 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 67 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 13669)^6834 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 13669)^4556 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 13669)^804 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 13669)^204 ≠ 1
      reduce_mod_char; decide


theorem prime_4021 : Nat.Prime 4021 := by norm_num

theorem prime_15368263 : Nat.Prime 15368263 := by
  apply lucas_primality 15368263 (3 : ZMod 15368263)
  · change (3 : ZMod 15368263)^15368262 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15368263-1) [2, 3, 7, 7, 13, 4021] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_4021 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 4021 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 15368263)^7684131 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15368263)^5122754 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15368263)^2195466 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15368263)^1182174 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 15368263)^3822 ≠ 1
      reduce_mod_char; decide


theorem prime_3659 : Nat.Prime 3659 := by norm_num

theorem prime_7131054373 : Nat.Prime 7131054373 := by
  apply lucas_primality 7131054373 (2 : ZMod 7131054373)
  · change (2 : ZMod 7131054373)^7131054372 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (7131054373-1) [2, 2, 3, 13, 13, 31, 31, 3659] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_13 (Factorization.mul prime_31 (Factorization.mul prime_31 (Factorization.mul prime_3659 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 31 ∨ q = 3659 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 7131054373)^3565527186 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7131054373)^2377018124 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7131054373)^548542644 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7131054373)^230034012 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 7131054373)^1948908 ≠ 1
      reduce_mod_char; decide


theorem prime_42786326239 : Nat.Prime 42786326239 := by
  apply lucas_primality 42786326239 (3 : ZMod 42786326239)
  · change (3 : ZMod 42786326239)^42786326238 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (42786326239-1) [2, 3, 7131054373] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7131054373 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7131054373 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 42786326239)^21393163119 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 42786326239)^14262108746 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 42786326239)^6 ≠ 1
      reduce_mod_char; decide


theorem state_506 : Certified 512801587942327127383107 3589611115596289891681740 :=
  skip_cert (n := 512801587942327127383106) (x := 3589611115596289891681741) (t := 1) state_505 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_71 (Factorization.mul prime_13669 (Factorization.mul prime_15368263 (Factorization.mul prime_42786326239 Factorization.one))))))) (by decide)

theorem state_507 : Certified 512801587942327127383108 3589611115596289891681725 :=
  jump_cert (n := 512801587942327127383107) (x := 3589611115596289891681740) state_506 (by decide) (by decide) (by decide)

theorem prime_26713 : Nat.Prime 26713 := by
  apply lucas_primality 26713 (10 : ZMod 26713)
  · change (10 : ZMod 26713)^26712 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (26713-1) [2, 2, 2, 3, 3, 7, 53] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_53 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 53 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 26713)^13356 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 26713)^8904 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 26713)^3816 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 26713)^504 ≠ 1
      reduce_mod_char; decide


theorem prime_267131 : Nat.Prime 267131 := by
  apply lucas_primality 267131 (2 : ZMod 267131)
  · change (2 : ZMod 267131)^267130 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (267131-1) [2, 5, 26713] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_26713 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 26713 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 267131)^133565 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 267131)^53426 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 267131)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_4789 : Nat.Prime 4789 := by norm_num

theorem prime_14447 : Nat.Prime 14447 := by
  apply lucas_primality 14447 (5 : ZMod 14447)
  · change (5 : ZMod 14447)^14446 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14447-1) [2, 31, 233] := (Factorization.mul prime_2 (Factorization.mul prime_31 (Factorization.mul prime_233 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 31 ∨ q = 233 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 14447)^7223 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 14447)^466 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 14447)^62 ≠ 1
      reduce_mod_char; decide


theorem prime_643619 : Nat.Prime 643619 := by
  apply lucas_primality 643619 (2 : ZMod 643619)
  · change (2 : ZMod 643619)^643618 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (643619-1) [2, 41, 47, 167] := (Factorization.mul prime_2 (Factorization.mul prime_41 (Factorization.mul prime_47 (Factorization.mul prime_167 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 41 ∨ q = 47 ∨ q = 167 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 643619)^321809 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 643619)^15698 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 643619)^13694 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 643619)^3854 ≠ 1
      reduce_mod_char; decide


theorem prime_6806402223277 : Nat.Prime 6806402223277 := by
  apply lucas_primality 6806402223277 (5 : ZMod 6806402223277)
  · change (5 : ZMod 6806402223277)^6806402223276 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6806402223277-1) [2, 2, 3, 61, 14447, 643619] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_61 (Factorization.mul prime_14447 (Factorization.mul prime_643619 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 61 ∨ q = 14447 ∨ q = 643619 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 6806402223277)^3403201111638 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6806402223277)^2268800741092 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6806402223277)^111580364316 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6806402223277)^471129108 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 6806402223277)^10575204 ≠ 1
      reduce_mod_char; decide


theorem prime_231417675591419 : Nat.Prime 231417675591419 := by
  apply lucas_primality 231417675591419 (2 : ZMod 231417675591419)
  · change (2 : ZMod 231417675591419)^231417675591418 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (231417675591419-1) [2, 17, 6806402223277] := (Factorization.mul prime_2 (Factorization.mul prime_17 (Factorization.mul prime_6806402223277 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 17 ∨ q = 6806402223277 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 231417675591419)^115708837795709 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 231417675591419)^13612804446554 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 231417675591419)^34 ≠ 1
      reduce_mod_char; decide


theorem state_508 : Certified 512801587942327127383164 3589611115596289891681669 :=
  skip_cert (n := 512801587942327127383108) (x := 3589611115596289891681725) (t := 56) state_507 (by decide) (by decide) (Factorization.mul prime_97 (Factorization.mul prime_4789 (Factorization.mul prime_267131 (Factorization.mul prime_231417675591419 Factorization.one)))) (by decide)

theorem state_509 : Certified 512801587942327127383165 3589611115596289891681572 :=
  jump_cert (n := 512801587942327127383164) (x := 3589611115596289891681669) state_508 (by decide) (by decide) (by decide)

theorem prime_163344707 : Nat.Prime 163344707 := by
  apply lucas_primality 163344707 (2 : ZMod 163344707)
  · change (2 : ZMod 163344707)^163344706 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (163344707-1) [2, 7, 557, 20947] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_557 (Factorization.mul prime_20947 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 557 ∨ q = 20947 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 163344707)^81672353 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 163344707)^23334958 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 163344707)^293258 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 163344707)^7798 ≠ 1
      reduce_mod_char; decide


theorem prime_11779 : Nat.Prime 11779 := by
  apply lucas_primality 11779 (2 : ZMod 11779)
  · change (2 : ZMod 11779)^11778 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11779-1) [2, 3, 13, 151] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_151 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 151 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 11779)^5889 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11779)^3926 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11779)^906 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 11779)^78 ≠ 1
      reduce_mod_char; decide


theorem prime_4261 : Nat.Prime 4261 := by norm_num

theorem prime_42611 : Nat.Prime 42611 := by
  apply lucas_primality 42611 (2 : ZMod 42611)
  · change (2 : ZMod 42611)^42610 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (42611-1) [2, 5, 4261] := (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_4261 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 4261 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 42611)^21305 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 42611)^8522 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 42611)^10 ≠ 1
      reduce_mod_char; decide


theorem prime_1333809523 : Nat.Prime 1333809523 := by
  apply lucas_primality 1333809523 (2 : ZMod 1333809523)
  · change (2 : ZMod 1333809523)^1333809522 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1333809523-1) [2, 3, 3, 37, 47, 42611] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_37 (Factorization.mul prime_47 (Factorization.mul prime_42611 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 37 ∨ q = 47 ∨ q = 42611 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1333809523)^666904761 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1333809523)^444603174 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1333809523)^36048906 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1333809523)^28378926 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1333809523)^31302 ≠ 1
      reduce_mod_char; decide


theorem prime_94265654228503 : Nat.Prime 94265654228503 := by
  apply lucas_primality 94265654228503 (3 : ZMod 94265654228503)
  · change (3 : ZMod 94265654228503)^94265654228502 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (94265654228503-1) [2, 3, 11779, 1333809523] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11779 (Factorization.mul prime_1333809523 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11779 ∨ q = 1333809523 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 94265654228503)^47132827114251 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94265654228503)^31421884742834 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94265654228503)^8002857138 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 94265654228503)^70674 ≠ 1
      reduce_mod_char; decide


theorem state_510 : Certified 512801587942327127383167 3589611115596289891681570 :=
  skip_cert (n := 512801587942327127383165) (x := 3589611115596289891681572) (t := 2) state_509 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_373 (Factorization.mul prime_163344707 (Factorization.mul prime_94265654228503 Factorization.one)))) (by decide)

theorem state_511 : Certified 512801587942327127383168 3589611115596289891681565 :=
  jump_cert (n := 512801587942327127383167) (x := 3589611115596289891681570) state_510 (by decide) (by decide) (by decide)

theorem prime_1831 : Nat.Prime 1831 := by norm_num

theorem prime_5843 : Nat.Prime 5843 := by
  apply lucas_primality 5843 (2 : ZMod 5843)
  · change (2 : ZMod 5843)^5842 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5843-1) [2, 23, 127] := (Factorization.mul prime_2 (Factorization.mul prime_23 (Factorization.mul prime_127 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 23 ∨ q = 127 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 5843)^2921 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5843)^254 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 5843)^46 ≠ 1
      reduce_mod_char; decide


theorem prime_5533344336943 : Nat.Prime 5533344336943 := by
  apply lucas_primality 5533344336943 (5 : ZMod 5533344336943)
  · change (5 : ZMod 5533344336943)^5533344336942 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (5533344336943-1) [2, 3, 3, 3, 2621, 5843, 6691] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_2621 (Factorization.mul prime_5843 (Factorization.mul prime_6691 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2621 ∨ q = 5843 ∨ q = 6691 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 5533344336943)^2766672168471 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5533344336943)^1844448112314 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5533344336943)^2111157702 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5533344336943)^947003994 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 5533344336943)^826983162 ≠ 1
      reduce_mod_char; decide


theorem prime_671174891898525665719 : Nat.Prime 671174891898525665719 := by
  apply lucas_primality 671174891898525665719 (3 : ZMod 671174891898525665719)
  · change (3 : ZMod 671174891898525665719)^671174891898525665718 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (671174891898525665719-1) [2, 3, 61, 181, 1831, 5533344336943] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_61 (Factorization.mul prime_181 (Factorization.mul prime_1831 (Factorization.mul prime_5533344336943 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 61 ∨ q = 181 ∨ q = 1831 ∨ q = 5533344336943 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 671174891898525665719)^335587445949262832859 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 671174891898525665719)^223724963966175221906 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 671174891898525665719)^11002867080303699438 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 671174891898525665719)^3708148574025003678 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 671174891898525665719)^366561928945125978 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 671174891898525665719)^121296426 ≠ 1
      reduce_mod_char; decide


theorem prime_9572296308256773044484379 : Nat.Prime 9572296308256773044484379 := by
  apply lucas_primality 9572296308256773044484379 (2 : ZMod 9572296308256773044484379)
  · change (2 : ZMod 9572296308256773044484379)^9572296308256773044484378 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9572296308256773044484379-1) [2, 3, 2377, 671174891898525665719] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2377 (Factorization.mul prime_671174891898525665719 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2377 ∨ q = 671174891898525665719 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 9572296308256773044484379)^4786148154128386522242189 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9572296308256773044484379)^3190765436085591014828126 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9572296308256773044484379)^4027049351391153994314 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 9572296308256773044484379)^14262 ≠ 1
      reduce_mod_char; decide


theorem state_512 : Certified 512801587942327127383170 3589611115596289891681563 :=
  skip_cert (n := 512801587942327127383168) (x := 3589611115596289891681565) (t := 2) state_511 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_9572296308256773044484379 Factorization.one)) (by decide)

theorem state_513 : Certified 512801587942327127383171 3589611115596289891681560 :=
  jump_cert (n := 512801587942327127383170) (x := 3589611115596289891681563) state_512 (by decide) (by decide) (by decide)

theorem prime_409 : Nat.Prime 409 := by norm_num

theorem prime_282634543 : Nat.Prime 282634543 := by
  apply lucas_primality 282634543 (3 : ZMod 282634543)
  · change (3 : ZMod 282634543)^282634542 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (282634543-1) [2, 3, 3, 3, 67, 191, 409] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_67 (Factorization.mul prime_191 (Factorization.mul prime_409 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 67 ∨ q = 191 ∨ q = 409 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 282634543)^141317271 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 282634543)^94211514 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 282634543)^4218426 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 282634543)^1479762 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 282634543)^691038 ≠ 1
      reduce_mod_char; decide


theorem prime_24733 : Nat.Prime 24733 := by
  apply lucas_primality 24733 (2 : ZMod 24733)
  · change (2 : ZMod 24733)^24732 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (24733-1) [2, 2, 3, 3, 3, 229] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_229 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 229 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 24733)^12366 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24733)^8244 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 24733)^108 ≠ 1
      reduce_mod_char; decide


theorem prime_11533492561 : Nat.Prime 11533492561 := by
  apply lucas_primality 11533492561 (22 : ZMod 11533492561)
  · change (22 : ZMod 11533492561)^11533492560 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (11533492561-1) [2, 2, 2, 2, 3, 5, 29, 67, 24733] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_29 (Factorization.mul prime_67 (Factorization.mul prime_24733 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 29 ∨ q = 67 ∨ q = 24733 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (22 : ZMod 11533492561)^5766746280 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 11533492561)^3844497520 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 11533492561)^2306698512 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 11533492561)^397706640 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 11533492561)^172141680 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 11533492561)^466320 ≠ 1
      reduce_mod_char; decide


theorem state_514 : Certified 512801587942327127383190 3589611115596289891681541 :=
  skip_cert (n := 512801587942327127383171) (x := 3589611115596289891681560) (t := 19) state_513 (by decide) (by decide) (Factorization.mul prime_53 (Factorization.mul prime_359 (Factorization.mul prime_463 (Factorization.mul prime_282634543 (Factorization.mul prime_11533492561 Factorization.one))))) (by decide)

theorem state_515 : Certified 512801587942327127383191 3589611115596289891681488 :=
  jump_cert (n := 512801587942327127383190) (x := 3589611115596289891681541) state_514 (by decide) (by decide) (by decide)

theorem state_516 : Certified 512801587942327127383192 3589611115596289891681485 :=
  jump_cert (n := 512801587942327127383191) (x := 3589611115596289891681488) state_515 (by decide) (by decide) (by decide)

theorem state_517 : Certified 512801587942327127383193 3589611115596289891681480 :=
  jump_cert (n := 512801587942327127383192) (x := 3589611115596289891681485) state_516 (by decide) (by decide) (by decide)

theorem prime_119611 : Nat.Prime 119611 := by
  apply lucas_primality 119611 (2 : ZMod 119611)
  · change (2 : ZMod 119611)^119610 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (119611-1) [2, 3, 3, 3, 5, 443] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_443 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 443 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 119611)^59805 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 119611)^39870 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 119611)^23922 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 119611)^270 ≠ 1
      reduce_mod_char; decide


theorem prime_6519995611 : Nat.Prime 6519995611 := by
  apply lucas_primality 6519995611 (2 : ZMod 6519995611)
  · change (2 : ZMod 6519995611)^6519995610 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6519995611-1) [2, 3, 5, 23, 79, 119611] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_23 (Factorization.mul prime_79 (Factorization.mul prime_119611 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 23 ∨ q = 79 ∨ q = 119611 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 6519995611)^3259997805 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6519995611)^2173331870 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6519995611)^1303999122 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6519995611)^283478070 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6519995611)^82531590 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 6519995611)^54510 ≠ 1
      reduce_mod_char; decide


theorem prime_304009 : Nat.Prime 304009 := by
  apply lucas_primality 304009 (7 : ZMod 304009)
  · change (7 : ZMod 304009)^304008 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (304009-1) [2, 2, 2, 3, 53, 239] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_53 (Factorization.mul prime_239 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 53 ∨ q = 239 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (7 : ZMod 304009)^152004 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 304009)^101336 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 304009)^5736 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 304009)^1272 ≠ 1
      reduce_mod_char; decide


theorem prime_1517687 : Nat.Prime 1517687 := by
  apply lucas_primality 1517687 (5 : ZMod 1517687)
  · change (5 : ZMod 1517687)^1517686 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1517687-1) [2, 29, 137, 191] := (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_137 (Factorization.mul prime_191 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 137 ∨ q = 191 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 1517687)^758843 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1517687)^52334 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1517687)^11078 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1517687)^7946 ≠ 1
      reduce_mod_char; decide


theorem prime_34142897531543 : Nat.Prime 34142897531543 := by
  apply lucas_primality 34142897531543 (5 : ZMod 34142897531543)
  · change (5 : ZMod 34142897531543)^34142897531542 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (34142897531543-1) [2, 37, 304009, 1517687] := (Factorization.mul prime_2 (Factorization.mul prime_37 (Factorization.mul prime_304009 (Factorization.mul prime_1517687 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 37 ∨ q = 304009 ∨ q = 1517687 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 34142897531543)^17071448765771 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 34142897531543)^922781014366 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 34142897531543)^112308838 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 34142897531543)^22496666 ≠ 1
      reduce_mod_char; decide


theorem state_518 : Certified 512801587942327127383194 3589611115596289891681479 :=
  skip_cert (n := 512801587942327127383193) (x := 3589611115596289891681480) (t := 1) state_517 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_43 (Factorization.mul prime_6519995611 (Factorization.mul prime_34142897531543 Factorization.one)))) (by decide)

theorem state_519 : Certified 512801587942327127383195 3589611115596289891681476 :=
  jump_cert (n := 512801587942327127383194) (x := 3589611115596289891681479) state_518 (by decide) (by decide) (by decide)

theorem prime_1521799597 : Nat.Prime 1521799597 := by
  apply lucas_primality 1521799597 (2 : ZMod 1521799597)
  · change (2 : ZMod 1521799597)^1521799596 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1521799597-1) [2, 2, 3, 3, 3, 193, 73009] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_193 (Factorization.mul prime_73009 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 193 ∨ q = 73009 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 1521799597)^760899798 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1521799597)^507266532 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1521799597)^7884972 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 1521799597)^20844 ≠ 1
      reduce_mod_char; decide


theorem prime_659 : Nat.Prime 659 := by norm_num

theorem prime_20359 : Nat.Prime 20359 := by
  apply lucas_primality 20359 (11 : ZMod 20359)
  · change (11 : ZMod 20359)^20358 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (20359-1) [2, 3, 3, 3, 13, 29] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_29 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 29 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (11 : ZMod 20359)^10179 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 20359)^6786 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 20359)^1566 ≠ 1
      reduce_mod_char; decide
    · change (11 : ZMod 20359)^702 ≠ 1
      reduce_mod_char; decide


theorem prime_171088240913 : Nat.Prime 171088240913 := by
  apply lucas_primality 171088240913 (3 : ZMod 171088240913)
  · change (3 : ZMod 171088240913)^171088240912 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (171088240913-1) [2, 2, 2, 2, 659, 797, 20359] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_659 (Factorization.mul prime_797 (Factorization.mul prime_20359 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 659 ∨ q = 797 ∨ q = 20359 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 171088240913)^85544120456 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 171088240913)^259617968 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 171088240913)^214665296 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 171088240913)^8403568 ≠ 1
      reduce_mod_char; decide


theorem prime_277505126760887 : Nat.Prime 277505126760887 := by
  apply lucas_primality 277505126760887 (5 : ZMod 277505126760887)
  · change (5 : ZMod 277505126760887)^277505126760886 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (277505126760887-1) [2, 811, 171088240913] := (Factorization.mul prime_2 (Factorization.mul prime_811 (Factorization.mul prime_171088240913 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 811 ∨ q = 171088240913 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 277505126760887)^138752563380443 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 277505126760887)^342176481826 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 277505126760887)^1622 ≠ 1
      reduce_mod_char; decide


theorem prime_844614380140303503925079 : Nat.Prime 844614380140303503925079 := by
  apply lucas_primality 844614380140303503925079 (7 : ZMod 844614380140303503925079)
  · change (7 : ZMod 844614380140303503925079)^844614380140303503925078 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (844614380140303503925079-1) [2, 1521799597, 277505126760887] := (Factorization.mul prime_2 (Factorization.mul prime_1521799597 (Factorization.mul prime_277505126760887 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 1521799597 ∨ q = 277505126760887 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (7 : ZMod 844614380140303503925079)^422307190070151751962539 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 844614380140303503925079)^555010253521774 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 844614380140303503925079)^3043599194 ≠ 1
      reduce_mod_char; decide


theorem prime_1689228760280607007850159 : Nat.Prime 1689228760280607007850159 := by
  apply lucas_primality 1689228760280607007850159 (7 : ZMod 1689228760280607007850159)
  · change (7 : ZMod 1689228760280607007850159)^1689228760280607007850158 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1689228760280607007850159-1) [2, 844614380140303503925079] := (Factorization.mul prime_2 (Factorization.mul prime_844614380140303503925079 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 844614380140303503925079 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (7 : ZMod 1689228760280607007850159)^844614380140303503925079 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 1689228760280607007850159)^2 ≠ 1
      reduce_mod_char; decide


theorem state_520 : Certified 512801587942327127383200 3589611115596289891681471 :=
  skip_cert (n := 512801587942327127383195) (x := 3589611115596289891681476) (t := 5) state_519 (by decide) (by decide) (Factorization.mul prime_17 (Factorization.mul prime_1689228760280607007850159 Factorization.one)) (by decide)

theorem state_521 : Certified 512801587942327127383201 3589611115596289891681454 :=
  jump_cert (n := 512801587942327127383200) (x := 3589611115596289891681471) state_520 (by decide) (by decide) (by decide)

theorem prime_1523 : Nat.Prime 1523 := by norm_num

theorem prime_100519 : Nat.Prime 100519 := by
  apply lucas_primality 100519 (6 : ZMod 100519)
  · change (6 : ZMod 100519)^100518 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (100519-1) [2, 3, 11, 1523] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_1523 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 1523 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 100519)^50259 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 100519)^33506 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 100519)^9138 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 100519)^66 ≠ 1
      reduce_mod_char; decide


theorem prime_6163 : Nat.Prime 6163 := by
  apply lucas_primality 6163 (3 : ZMod 6163)
  · change (3 : ZMod 6163)^6162 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6163-1) [2, 3, 13, 79] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_13 (Factorization.mul prime_79 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 79 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 6163)^3081 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6163)^2054 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6163)^474 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6163)^78 ≠ 1
      reduce_mod_char; decide


theorem prime_320477 : Nat.Prime 320477 := by
  apply lucas_primality 320477 (2 : ZMod 320477)
  · change (2 : ZMod 320477)^320476 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (320477-1) [2, 2, 13, 6163] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_6163 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 6163 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 320477)^160238 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 320477)^24652 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 320477)^52 ≠ 1
      reduce_mod_char; decide


theorem prime_3217 : Nat.Prime 3217 := by norm_num

theorem prime_598363 : Nat.Prime 598363 := by
  apply lucas_primality 598363 (2 : ZMod 598363)
  · change (2 : ZMod 598363)^598362 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (598363-1) [2, 3, 31, 3217] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_31 (Factorization.mul prime_3217 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 31 ∨ q = 3217 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 598363)^299181 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 598363)^199454 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 598363)^19302 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 598363)^186 ≠ 1
      reduce_mod_char; decide


theorem prime_2711 : Nat.Prime 2711 := by norm_num

theorem prime_16267 : Nat.Prime 16267 := by
  apply lucas_primality 16267 (3 : ZMod 16267)
  · change (3 : ZMod 16267)^16266 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (16267-1) [2, 3, 2711] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_2711 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 2711 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 16267)^8133 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16267)^5422 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 16267)^6 ≠ 1
      reduce_mod_char; decide


theorem prime_780817 : Nat.Prime 780817 := by
  apply lucas_primality 780817 (5 : ZMod 780817)
  · change (5 : ZMod 780817)^780816 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (780817-1) [2, 2, 2, 2, 3, 16267] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_16267 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 16267 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 780817)^390408 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 780817)^260272 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 780817)^48 ≠ 1
      reduce_mod_char; decide


theorem prime_496599613 : Nat.Prime 496599613 := by
  apply lucas_primality 496599613 (6 : ZMod 496599613)
  · change (6 : ZMod 496599613)^496599612 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (496599613-1) [2, 2, 3, 53, 780817] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_53 (Factorization.mul prime_780817 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 53 ∨ q = 780817 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (6 : ZMod 496599613)^248299806 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 496599613)^165533204 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 496599613)^9369804 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 496599613)^636 ≠ 1
      reduce_mod_char; decide


theorem state_522 : Certified 512801587942327127383203 3589611115596289891681452 :=
  skip_cert (n := 512801587942327127383201) (x := 3589611115596289891681454) (t := 2) state_521 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_100519 (Factorization.mul prime_320477 (Factorization.mul prime_598363 (Factorization.mul prime_496599613 Factorization.one))))) (by decide)

theorem state_523 : Certified 512801587942327127383204 3589611115596289891681449 :=
  jump_cert (n := 512801587942327127383203) (x := 3589611115596289891681452) state_522 (by decide) (by decide) (by decide)

theorem prime_479 : Nat.Prime 479 := by norm_num

theorem prime_6073721 : Nat.Prime 6073721 := by
  apply lucas_primality 6073721 (3 : ZMod 6073721)
  · change (3 : ZMod 6073721)^6073720 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (6073721-1) [2, 2, 2, 5, 317, 479] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_317 (Factorization.mul prime_479 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 317 ∨ q = 479 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 6073721)^3036860 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6073721)^1214744 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6073721)^19160 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 6073721)^12680 ≠ 1
      reduce_mod_char; decide


theorem prime_22381 : Nat.Prime 22381 := by
  apply lucas_primality 22381 (10 : ZMod 22381)
  · change (10 : ZMod 22381)^22380 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (22381-1) [2, 2, 3, 5, 373] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_373 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 373 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (10 : ZMod 22381)^11190 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 22381)^7460 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 22381)^4476 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 22381)^60 ≠ 1
      reduce_mod_char; decide


theorem prime_4968583 : Nat.Prime 4968583 := by
  apply lucas_primality 4968583 (5 : ZMod 4968583)
  · change (5 : ZMod 4968583)^4968582 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (4968583-1) [2, 3, 37, 22381] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_37 (Factorization.mul prime_22381 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 37 ∨ q = 22381 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 4968583)^2484291 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4968583)^1656194 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4968583)^134286 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 4968583)^222 ≠ 1
      reduce_mod_char; decide


theorem prime_19874333 : Nat.Prime 19874333 := by
  apply lucas_primality 19874333 (2 : ZMod 19874333)
  · change (2 : ZMod 19874333)^19874332 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (19874333-1) [2, 2, 4968583] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_4968583 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 4968583 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 19874333)^9937166 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 19874333)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_36847013383 : Nat.Prime 36847013383 := by
  apply lucas_primality 36847013383 (3 : ZMod 36847013383)
  · change (3 : ZMod 36847013383)^36847013382 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (36847013383-1) [2, 3, 3, 103, 19874333] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_103 (Factorization.mul prime_19874333 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 103 ∨ q = 19874333 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 36847013383)^18423506691 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 36847013383)^12282337794 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 36847013383)^357737994 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 36847013383)^1854 ≠ 1
      reduce_mod_char; decide


theorem prime_990237549130011004601813 : Nat.Prime 990237549130011004601813 := by
  apply lucas_primality 990237549130011004601813 (2 : ZMod 990237549130011004601813)
  · change (2 : ZMod 990237549130011004601813)^990237549130011004601812 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (990237549130011004601813-1) [2, 2, 11, 227, 443, 6073721, 36847013383] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_227 (Factorization.mul prime_443 (Factorization.mul prime_6073721 (Factorization.mul prime_36847013383 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 227 ∨ q = 443 ∨ q = 6073721 ∨ q = 36847013383 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 990237549130011004601813)^495118774565005502300906 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 990237549130011004601813)^90021595375455545872892 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 990237549130011004601813)^4362279952114585923356 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 990237549130011004601813)^2235299207968422132284 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 990237549130011004601813)^163036390563545972 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 990237549130011004601813)^26874296129164 ≠ 1
      reduce_mod_char; decide


theorem state_524 : Certified 512801587942327127383215 3589611115596289891681438 :=
  skip_cert (n := 512801587942327127383204) (x := 3589611115596289891681449) (t := 11) state_523 (by decide) (by decide) (Factorization.mul prime_29 (Factorization.mul prime_990237549130011004601813 Factorization.one)) (by decide)

theorem state_525 : Certified 512801587942327127383216 3589611115596289891681409 :=
  jump_cert (n := 512801587942327127383215) (x := 3589611115596289891681438) state_524 (by decide) (by decide) (by decide)

theorem prime_191453 : Nat.Prime 191453 := by
  apply lucas_primality 191453 (2 : ZMod 191453)
  · change (2 : ZMod 191453)^191452 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (191453-1) [2, 2, 23, 2081] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_23 (Factorization.mul prime_2081 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 23 ∨ q = 2081 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 191453)^95726 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 191453)^8324 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 191453)^92 ≠ 1
      reduce_mod_char; decide


theorem prime_8041027 : Nat.Prime 8041027 := by
  apply lucas_primality 8041027 (3 : ZMod 8041027)
  · change (3 : ZMod 8041027)^8041026 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (8041027-1) [2, 3, 7, 191453] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_191453 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 191453 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 8041027)^4020513 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8041027)^2680342 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8041027)^1148718 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 8041027)^42 ≠ 1
      reduce_mod_char; decide


theorem prime_32164109 : Nat.Prime 32164109 := by
  apply lucas_primality 32164109 (2 : ZMod 32164109)
  · change (2 : ZMod 32164109)^32164108 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (32164109-1) [2, 2, 8041027] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_8041027 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 8041027 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 32164109)^16082054 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 32164109)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_64328219 : Nat.Prime 64328219 := by
  apply lucas_primality 64328219 (2 : ZMod 64328219)
  · change (2 : ZMod 64328219)^64328218 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (64328219-1) [2, 32164109] := (Factorization.mul prime_2 (Factorization.mul prime_32164109 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 32164109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 64328219)^32164109 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 64328219)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_438975766457 : Nat.Prime 438975766457 := by
  apply lucas_primality 438975766457 (3 : ZMod 438975766457)
  · change (3 : ZMod 438975766457)^438975766456 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (438975766457-1) [2, 2, 2, 853, 64328219] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_853 (Factorization.mul prime_64328219 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 853 ∨ q = 64328219 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 438975766457)^219487883228 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 438975766457)^514625752 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 438975766457)^6824 ≠ 1
      reduce_mod_char; decide


theorem prime_15803127592453 : Nat.Prime 15803127592453 := by
  apply lucas_primality 15803127592453 (5 : ZMod 15803127592453)
  · change (5 : ZMod 15803127592453)^15803127592452 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (15803127592453-1) [2, 2, 3, 3, 438975766457] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_438975766457 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 438975766457 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 15803127592453)^7901563796226 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15803127592453)^5267709197484 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 15803127592453)^36 ≠ 1
      reduce_mod_char; decide


theorem prime_821762634807557 : Nat.Prime 821762634807557 := by
  apply lucas_primality 821762634807557 (2 : ZMod 821762634807557)
  · change (2 : ZMod 821762634807557)^821762634807556 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (821762634807557-1) [2, 2, 13, 15803127592453] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_15803127592453 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 15803127592453 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 821762634807557)^410881317403778 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 821762634807557)^63212510369812 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 821762634807557)^52 ≠ 1
      reduce_mod_char; decide


theorem state_526 : Certified 512801587942327127383218 3589611115596289891681407 :=
  skip_cert (n := 512801587942327127383216) (x := 3589611115596289891681409) (t := 2) state_525 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_53 (Factorization.mul prime_157 (Factorization.mul prime_401 (Factorization.mul prime_3491 (Factorization.mul prime_821762634807557 Factorization.one)))))) (by decide)

theorem state_527 : Certified 512801587942327127383219 3589611115596289891681404 :=
  jump_cert (n := 512801587942327127383218) (x := 3589611115596289891681407) state_526 (by decide) (by decide) (by decide)

theorem prime_857 : Nat.Prime 857 := by norm_num

theorem prime_30853 : Nat.Prime 30853 := by
  apply lucas_primality 30853 (2 : ZMod 30853)
  · change (2 : ZMod 30853)^30852 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (30853-1) [2, 2, 3, 3, 857] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_857 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 857 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 30853)^15426 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 30853)^10284 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 30853)^36 ≠ 1
      reduce_mod_char; decide


theorem prime_39821 : Nat.Prime 39821 := by
  apply lucas_primality 39821 (2 : ZMod 39821)
  · change (2 : ZMod 39821)^39820 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (39821-1) [2, 2, 5, 11, 181] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_181 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 11 ∨ q = 181 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 39821)^19910 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 39821)^7964 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 39821)^3620 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 39821)^220 ≠ 1
      reduce_mod_char; decide


theorem prime_318569 : Nat.Prime 318569 := by
  apply lucas_primality 318569 (3 : ZMod 318569)
  · change (3 : ZMod 318569)^318568 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (318569-1) [2, 2, 2, 39821] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_39821 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 39821 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (3 : ZMod 318569)^159284 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 318569)^8 ≠ 1
      reduce_mod_char; decide


theorem prime_637139 : Nat.Prime 637139 := by
  apply lucas_primality 637139 (2 : ZMod 637139)
  · change (2 : ZMod 637139)^637138 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (637139-1) [2, 318569] := (Factorization.mul prime_2 (Factorization.mul prime_318569 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 318569 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 637139)^318569 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 637139)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_157261196537 : Nat.Prime 157261196537 := by
  apply lucas_primality 157261196537 (3 : ZMod 157261196537)
  · change (3 : ZMod 157261196537)^157261196536 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (157261196537-1) [2, 2, 2, 30853, 637139] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_30853 (Factorization.mul prime_637139 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 30853 ∨ q = 637139 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 157261196537)^78630598268 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 157261196537)^5097112 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 157261196537)^246824 ≠ 1
      reduce_mod_char; decide


theorem prime_152228838247817 : Nat.Prime 152228838247817 := by
  apply lucas_primality 152228838247817 (3 : ZMod 152228838247817)
  · change (3 : ZMod 152228838247817)^152228838247816 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (152228838247817-1) [2, 2, 2, 11, 11, 157261196537] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_11 (Factorization.mul prime_11 (Factorization.mul prime_157261196537 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 11 ∨ q = 157261196537 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 152228838247817)^76114419123908 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 152228838247817)^13838985295256 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 152228838247817)^968 ≠ 1
      reduce_mod_char; decide


theorem prime_37441 : Nat.Prime 37441 := by
  apply lucas_primality 37441 (17 : ZMod 37441)
  · change (17 : ZMod 37441)^37440 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (37441-1) [2, 2, 2, 2, 2, 2, 3, 3, 5, 13] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_13 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (17 : ZMod 37441)^18720 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 37441)^12480 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 37441)^7488 ≠ 1
      reduce_mod_char; decide
    · change (17 : ZMod 37441)^2880 ≠ 1
      reduce_mod_char; decide


theorem prime_2171579 : Nat.Prime 2171579 := by
  apply lucas_primality 2171579 (2 : ZMod 2171579)
  · change (2 : ZMod 2171579)^2171578 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2171579-1) [2, 29, 37441] := (Factorization.mul prime_2 (Factorization.mul prime_29 (Factorization.mul prime_37441 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 29 ∨ q = 37441 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 2171579)^1085789 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2171579)^74882 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2171579)^58 ≠ 1
      reduce_mod_char; decide


theorem prime_86869 : Nat.Prime 86869 := by
  apply lucas_primality 86869 (2 : ZMod 86869)
  · change (2 : ZMod 86869)^86868 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (86869-1) [2, 2, 3, 3, 19, 127] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_127 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 127 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 86869)^43434 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 86869)^28956 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 86869)^4572 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 86869)^684 ≠ 1
      reduce_mod_char; decide


theorem state_528 : Certified 512801587942327127415653 3589611115596289891648970 :=
  skip_cert (n := 512801587942327127383219) (x := 3589611115596289891681404) (t := 32434) state_527 (by decide) (by decide) (Factorization.mul prime_86869 (Factorization.mul prime_2171579 (Factorization.mul prime_152228838247817 Factorization.one))) (by decide)

theorem state_529 : Certified 512801587942327127415654 3589611115596289891562101 :=
  jump_cert (n := 512801587942327127415653) (x := 3589611115596289891648970) state_528 (by decide) (by decide) (by decide)

theorem prime_1009 : Nat.Prime 1009 := by norm_num

theorem prime_1036777771 : Nat.Prime 1036777771 := by
  apply lucas_primality 1036777771 (10 : ZMod 1036777771)
  · change (10 : ZMod 1036777771)^1036777770 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1036777771-1) [2, 3, 3, 5, 7, 7, 233, 1009] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_7 (Factorization.mul prime_233 (Factorization.mul prime_1009 Factorization.one))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 233 ∨ q = 1009 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (10 : ZMod 1036777771)^518388885 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1036777771)^345592590 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1036777771)^207355554 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1036777771)^148111110 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1036777771)^4449690 ≠ 1
      reduce_mod_char; decide
    · change (10 : ZMod 1036777771)^1027530 ≠ 1
      reduce_mod_char; decide


theorem prime_430835076294593 : Nat.Prime 430835076294593 := by
  apply lucas_primality 430835076294593 (3 : ZMod 430835076294593)
  · change (3 : ZMod 430835076294593)^430835076294592 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (430835076294593-1) [2, 2, 2, 2, 2, 2, 43, 151, 1036777771] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_43 (Factorization.mul prime_151 (Factorization.mul prime_1036777771 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 43 ∨ q = 151 ∨ q = 1036777771 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 430835076294593)^215417538147296 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 430835076294593)^10019420378944 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 430835076294593)^2853212425792 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 430835076294593)^415552 ≠ 1
      reduce_mod_char; decide


theorem prime_316583 : Nat.Prime 316583 := by
  apply lucas_primality 316583 (5 : ZMod 316583)
  · change (5 : ZMod 316583)^316582 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (316583-1) [2, 7, 22613] := (Factorization.mul prime_2 (Factorization.mul prime_7 (Factorization.mul prime_22613 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 7 ∨ q = 22613 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (5 : ZMod 316583)^158291 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 316583)^45226 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 316583)^14 ≠ 1
      reduce_mod_char; decide


theorem prime_66654017987 : Nat.Prime 66654017987 := by
  apply lucas_primality 66654017987 (2 : ZMod 66654017987)
  · change (2 : ZMod 66654017987)^66654017986 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (66654017987-1) [2, 23, 23, 199, 316583] := (Factorization.mul prime_2 (Factorization.mul prime_23 (Factorization.mul prime_23 (Factorization.mul prime_199 (Factorization.mul prime_316583 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 23 ∨ q = 199 ∨ q = 316583 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (2 : ZMod 66654017987)^33327008993 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 66654017987)^2898000782 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 66654017987)^334944814 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 66654017987)^210542 ≠ 1
      reduce_mod_char; decide


theorem state_530 : Certified 512801587942335459124467 3589611115596281559853288 :=
  skip_cert (n := 512801587942327127415654) (x := 3589611115596289891562101) (t := 8331708813) state_529 (by decide) (by decide) (Factorization.mul prime_66654017987 (Factorization.mul prime_430835076294593 Factorization.one)) (by decide)

theorem state_531 : Certified 512801587942335459124468 3589611115596214905835301 :=
  jump_cert (n := 512801587942335459124467) (x := 3589611115596281559853288) state_530 (by decide) (by decide) (by decide)

theorem prime_1580713 : Nat.Prime 1580713 := by
  apply lucas_primality 1580713 (5 : ZMod 1580713)
  · change (5 : ZMod 1580713)^1580712 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1580713-1) [2, 2, 2, 3, 7, 97, 97] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_97 (Factorization.mul prime_97 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 97 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 1580713)^790356 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1580713)^526904 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1580713)^225816 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 1580713)^16296 ≠ 1
      reduce_mod_char; decide


theorem prime_48397 : Nat.Prime 48397 := by
  apply lucas_primality 48397 (5 : ZMod 48397)
  · change (5 : ZMod 48397)^48396 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (48397-1) [2, 2, 3, 37, 109] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_37 (Factorization.mul prime_109 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 37 ∨ q = 109 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (5 : ZMod 48397)^24198 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 48397)^16132 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 48397)^1308 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 48397)^444 ≠ 1
      reduce_mod_char; decide


theorem prime_49655323 : Nat.Prime 49655323 := by
  apply lucas_primality 49655323 (3 : ZMod 49655323)
  · change (3 : ZMod 49655323)^49655322 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (49655323-1) [2, 3, 3, 3, 19, 48397] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_19 (Factorization.mul prime_48397 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 19 ∨ q = 48397 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl
    · change (3 : ZMod 49655323)^24827661 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49655323)^16551774 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49655323)^2613438 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 49655323)^1026 ≠ 1
      reduce_mod_char; decide


theorem prime_165318923495848459781 : Nat.Prime 165318923495848459781 := by
  apply lucas_primality 165318923495848459781 (2 : ZMod 165318923495848459781)
  · change (2 : ZMod 165318923495848459781)^165318923495848459780 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (165318923495848459781-1) [2, 2, 5, 53, 1987, 1580713, 49655323] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_53 (Factorization.mul prime_1987 (Factorization.mul prime_1580713 (Factorization.mul prime_49655323 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 53 ∨ q = 1987 ∨ q = 1580713 ∨ q = 49655323 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 165318923495848459781)^82659461747924229890 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 165318923495848459781)^33063784699169691956 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 165318923495848459781)^3119224971619782260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 165318923495848459781)^83200263460416940 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 165318923495848459781)^104585034409060 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 165318923495848459781)^3329329334860 ≠ 1
      reduce_mod_char; decide


theorem prime_9572296308256617518239463 : Nat.Prime 9572296308256617518239463 := by
  apply lucas_primality 9572296308256617518239463 (5 : ZMod 9572296308256617518239463)
  · change (5 : ZMod 9572296308256617518239463)^9572296308256617518239462 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (9572296308256617518239463-1) [2, 13, 17, 131, 165318923495848459781] := (Factorization.mul prime_2 (Factorization.mul prime_13 (Factorization.mul prime_17 (Factorization.mul prime_131 (Factorization.mul prime_165318923495848459781 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 13 ∨ q = 17 ∨ q = 131 ∨ q = 165318923495848459781 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 9572296308256617518239463)^4786148154128308759119731 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 9572296308256617518239463)^736330485250509039864574 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 9572296308256617518239463)^563076253426859854014086 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 9572296308256617518239463)^73070964185165019223202 ≠ 1
      reduce_mod_char; decide
    · change (5 : ZMod 9572296308256617518239463)^57902 ≠ 1
      reduce_mod_char; decide


theorem state_532 : Certified 512801587942335459124470 3589611115596214905835299 :=
  skip_cert (n := 512801587942335459124468) (x := 3589611115596214905835301) (t := 2) state_531 (by decide) (by decide) (Factorization.mul prime_3 (Factorization.mul prime_9572296308256617518239463 Factorization.one)) (by decide)

theorem state_533 : Certified 512801587942335459124471 3589611115596214905835296 :=
  jump_cert (n := 512801587942335459124470) (x := 3589611115596214905835299) state_532 (by decide) (by decide) (by decide)

theorem prime_12161 : Nat.Prime 12161 := by
  apply lucas_primality 12161 (3 : ZMod 12161)
  · change (3 : ZMod 12161)^12160 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (12161-1) [2, 2, 2, 2, 2, 2, 2, 5, 19] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_5 (Factorization.mul prime_19 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 5 ∨ q = 19 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (3 : ZMod 12161)^6080 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12161)^2432 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 12161)^640 ≠ 1
      reduce_mod_char; decide


theorem prime_195781 : Nat.Prime 195781 := by
  apply lucas_primality 195781 (2 : ZMod 195781)
  · change (2 : ZMod 195781)^195780 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (195781-1) [2, 2, 3, 5, 13, 251] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_251 Factorization.one))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 251 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 195781)^97890 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 195781)^65260 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 195781)^39156 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 195781)^15060 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 195781)^780 ≠ 1
      reduce_mod_char; decide


theorem prime_39567294577001881 : Nat.Prime 39567294577001881 := by
  apply lucas_primality 39567294577001881 (22 : ZMod 39567294577001881)
  · change (22 : ZMod 39567294577001881)^39567294577001880 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (39567294577001881-1) [2, 2, 2, 3, 3, 5, 13, 53, 67, 12161, 195781] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_13 (Factorization.mul prime_53 (Factorization.mul prime_67 (Factorization.mul prime_12161 (Factorization.mul prime_195781 Factorization.one)))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 13 ∨ q = 53 ∨ q = 67 ∨ q = 12161 ∨ q = 195781 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (22 : ZMod 39567294577001881)^19783647288500940 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 39567294577001881)^13189098192333960 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 39567294577001881)^7913458915400376 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 39567294577001881)^3043638044384760 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 39567294577001881)^746552727867960 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 39567294577001881)^590556635477640 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 39567294577001881)^3253621789080 ≠ 1
      reduce_mod_char; decide
    · change (22 : ZMod 39567294577001881)^202099767480 ≠ 1
      reduce_mod_char; decide


theorem prime_57487 : Nat.Prime 57487 := by
  apply lucas_primality 57487 (6 : ZMod 57487)
  · change (6 : ZMod 57487)^57486 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (57487-1) [2, 3, 11, 13, 67] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_13 (Factorization.mul prime_67 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 13 ∨ q = 67 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 57487)^28743 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 57487)^19162 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 57487)^5226 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 57487)^4422 ≠ 1
      reduce_mod_char; decide
    · change (6 : ZMod 57487)^858 ≠ 1
      reduce_mod_char; decide


theorem state_534 : Certified 512801587942335459124472 3589611115596214905835295 :=
  skip_cert (n := 512801587942335459124471) (x := 3589611115596214905835296) (t := 1) state_533 (by decide) (by decide) (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_5 (Factorization.mul prime_101 (Factorization.mul prime_57487 (Factorization.mul prime_39567294577001881 Factorization.one)))))) (by decide)

theorem state_535 : Certified 512801587942335459124473 3589611115596214905835290 :=
  jump_cert (n := 512801587942335459124472) (x := 3589611115596214905835295) state_534 (by decide) (by decide) (by decide)

theorem state_536 : Certified 512801587942335459124474 3589611115596214905835281 :=
  jump_cert (n := 512801587942335459124473) (x := 3589611115596214905835290) state_535 (by decide) (by decide) (by decide)

theorem prime_2061388981 : Nat.Prime 2061388981 := by
  apply lucas_primality 2061388981 (2 : ZMod 2061388981)
  · change (2 : ZMod 2061388981)^2061388980 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (2061388981-1) [2, 2, 3, 3, 3, 5, 7, 41, 47, 283] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_7 (Factorization.mul prime_41 (Factorization.mul prime_47 (Factorization.mul prime_283 Factorization.one))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 41 ∨ q = 47 ∨ q = 283 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 2061388981)^1030694490 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2061388981)^687129660 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2061388981)^412277796 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2061388981)^294484140 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2061388981)^50277780 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2061388981)^43859340 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 2061388981)^7284060 ≠ 1
      reduce_mod_char; decide


theorem prime_14669 : Nat.Prime 14669 := by
  apply lucas_primality 14669 (2 : ZMod 14669)
  · change (2 : ZMod 14669)^14668 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (14669-1) [2, 2, 19, 193] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_19 (Factorization.mul prime_193 Factorization.one))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 19 ∨ q = 193 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 14669)^7334 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14669)^772 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 14669)^76 ≠ 1
      reduce_mod_char; decide


theorem prime_29339 : Nat.Prime 29339 := by
  apply lucas_primality 29339 (2 : ZMod 29339)
  · change (2 : ZMod 29339)^29338 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (29339-1) [2, 14669] := (Factorization.mul prime_2 (Factorization.mul prime_14669 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 14669 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 29339)^14669 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 29339)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_736174189 : Nat.Prime 736174189 := by
  apply lucas_primality 736174189 (2 : ZMod 736174189)
  · change (2 : ZMod 736174189)^736174188 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (736174189-1) [2, 2, 3, 3, 17, 41, 29339] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_3 (Factorization.mul prime_17 (Factorization.mul prime_41 (Factorization.mul prime_29339 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 41 ∨ q = 29339 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 736174189)^368087094 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 736174189)^245391396 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 736174189)^43304364 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 736174189)^17955468 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 736174189)^25092 ≠ 1
      reduce_mod_char; decide


theorem prime_610429 : Nat.Prime 610429 := by
  apply lucas_primality 610429 (2 : ZMod 610429)
  · change (2 : ZMod 610429)^610428 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (610429-1) [2, 2, 3, 7, 13, 13, 43] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_7 (Factorization.mul prime_13 (Factorization.mul prime_13 (Factorization.mul prime_43 Factorization.one)))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 43 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 610429)^305214 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 610429)^203476 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 610429)^87204 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 610429)^46956 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 610429)^14196 ≠ 1
      reduce_mod_char; decide


theorem state_537 : Certified 512801587942335459124481 3589611115596214905835274 :=
  skip_cert (n := 512801587942335459124474) (x := 3589611115596214905835281) (t := 7) state_536 (by decide) (by decide) (Factorization.mul prime_31 (Factorization.mul prime_610429 (Factorization.mul prime_736174189 (Factorization.mul prime_2061388981 Factorization.one)))) (by decide)

theorem state_538 : Certified 512801587942335459124482 3589611115596214905835243 :=
  jump_cert (n := 512801587942335459124481) (x := 3589611115596214905835274) state_537 (by decide) (by decide) (by decide)

theorem prime_225299 : Nat.Prime 225299 := by
  apply lucas_primality 225299 (2 : ZMod 225299)
  · change (2 : ZMod 225299)^225298 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (225299-1) [2, 127, 887] := (Factorization.mul prime_2 (Factorization.mul prime_127 (Factorization.mul prime_887 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 127 ∨ q = 887 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl
    · change (2 : ZMod 225299)^112649 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 225299)^1774 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 225299)^254 ≠ 1
      reduce_mod_char; decide


theorem prime_450599 : Nat.Prime 450599 := by
  apply lucas_primality 450599 (7 : ZMod 450599)
  · change (7 : ZMod 450599)^450598 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (450599-1) [2, 225299] := (Factorization.mul prime_2 (Factorization.mul prime_225299 Factorization.one))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 225299 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (7 : ZMod 450599)^225299 ≠ 1
      reduce_mod_char; decide
    · change (7 : ZMod 450599)^2 ≠ 1
      reduce_mod_char; decide


theorem prime_2707 : Nat.Prime 2707 := by norm_num

theorem prime_1207105441 : Nat.Prime 1207105441 := by
  apply lucas_primality 1207105441 (28 : ZMod 1207105441)
  · change (28 : ZMod 1207105441)^1207105440 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (1207105441-1) [2, 2, 2, 2, 2, 3, 5, 929, 2707] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_929 (Factorization.mul prime_2707 Factorization.one)))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 929 ∨ q = 2707 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (28 : ZMod 1207105441)^603552720 ≠ 1
      reduce_mod_char; decide
    · change (28 : ZMod 1207105441)^402368480 ≠ 1
      reduce_mod_char; decide
    · change (28 : ZMod 1207105441)^241421088 ≠ 1
      reduce_mod_char; decide
    · change (28 : ZMod 1207105441)^1299360 ≠ 1
      reduce_mod_char; decide
    · change (28 : ZMod 1207105441)^445920 ≠ 1
      reduce_mod_char; decide


theorem prime_44375610222043 : Nat.Prime 44375610222043 := by
  apply lucas_primality 44375610222043 (3 : ZMod 44375610222043)
  · change (3 : ZMod 44375610222043)^44375610222042 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (44375610222043-1) [2, 3, 11, 557, 1207105441] := (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_11 (Factorization.mul prime_557 (Factorization.mul prime_1207105441 Factorization.one)))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 11 ∨ q = 557 ∨ q = 1207105441 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 44375610222043)^22187805111021 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 44375610222043)^14791870074014 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 44375610222043)^4034146383822 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 44375610222043)^79668959106 ≠ 1
      reduce_mod_char; decide
    · change (3 : ZMod 44375610222043)^36762 ≠ 1
      reduce_mod_char; decide


theorem prime_177502440888173 : Nat.Prime 177502440888173 := by
  apply lucas_primality 177502440888173 (2 : ZMod 177502440888173)
  · change (2 : ZMod 177502440888173)^177502440888172 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (177502440888173-1) [2, 2, 44375610222043] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_44375610222043 Factorization.one)))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 44375610222043 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl
    · change (2 : ZMod 177502440888173)^88751220444086 ≠ 1
      reduce_mod_char; decide
    · change (2 : ZMod 177502440888173)^4 ≠ 1
      reduce_mod_char; decide


theorem prime_28716888924769852554718081 : Nat.Prime 28716888924769852554718081 := by
  apply lucas_primality 28716888924769852554718081 (14 : ZMod 28716888924769852554718081)
  · change (14 : ZMod 28716888924769852554718081)^28716888924769852554718080 = 1
    reduce_mod_char
  · intro q hq hd
    have hf : Factorization (28716888924769852554718081-1) [2, 2, 2, 2, 2, 2, 2, 3, 5, 11, 17, 450599, 177502440888173] := (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_2 (Factorization.mul prime_3 (Factorization.mul prime_5 (Factorization.mul prime_11 (Factorization.mul prime_17 (Factorization.mul prime_450599 (Factorization.mul prime_177502440888173 Factorization.one)))))))))))))
    have hm := hf.covers hq hd
    have cases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 11 ∨ q = 17 ∨ q = 450599 ∨ q = 177502440888173 := by simpa [or_assoc, or_left_comm, or_comm] using hm
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change (14 : ZMod 28716888924769852554718081)^14358444462384926277359040 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 28716888924769852554718081)^9572296308256617518239360 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 28716888924769852554718081)^5743377784953970510943616 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 28716888924769852554718081)^2610626265888168414065280 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 28716888924769852554718081)^1689228760280579562042240 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 28716888924769852554718081)^63730476376489633920 ≠ 1
      reduce_mod_char; decide
    · change (14 : ZMod 28716888924769852554718081)^161783064960 ≠ 1
      reduce_mod_char; decide


theorem state_539 : Certified 1000000000000000000000001 3102412703538550364959724 :=
  skip_cert (n := 512801587942335459124482) (x := 3589611115596214905835243) (t := 487198412057664540875519) state_538 (by decide) (by decide) (Factorization.mul prime_28716888924769852554718081 Factorization.one) (by decide)

theorem verified_through : ∀ n : ℕ, 2 < n → n ≤ 1000000000000000000000000 →
    GoodAt n (a n) := by
  intro n hn hbound
  exact state_539.2 n hn (by omega)

theorem zero_primes_through : ∀ n : ℕ, 2 < n → n ≤ 1000000000000000000000000 →
    a n = 0 → Nat.Prime (7*n+6) := by
  intro n hn hbound
  exact state_539.zeros n hn (by omega)

end CountdownSkip

#print axioms CountdownSkip.verified_through
#print axioms CountdownSkip.zero_primes_through
