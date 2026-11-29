import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-!
For odd a = v₂(n), count prime factors of a with multiplicity and omit those
congruent to 1 modulo 3. The forced primes 5, 17 and 83 use four factors of 3
in the unitary-divisor product. The primes 11, 23, 47 and 53 give the sharper
branch bounds below. With the count bounded, it suffices to bound the product
of the omitted factors and the size of an individual factor congruent to 2.

The cofactor argument, partition of the prime factors, and product estimate
are adapted from @Pixelstorm44's Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.
The unitary balance is from @DPS0340's parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod exists_prime_mod3
  facts S_sq prime_dvd_prime_pow kernel_balance_one three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

private theorem lift_odd {d m : ℕ} (hm : Odd m) (hd : d ∣ m) :
    2 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk := hm.of_dvd_nat (dvd_mul_left k d)
  simpa [pow_mul] using hk.nat_add_dvd_pow_add_pow (2 ^ d) 1

/-- Each successive factor either supplies another 3 to the power sum
or introduces a fresh prime divisor congruent to 2 modulo 3. -/
private theorem layers {m : ℕ} (hm : Odd m)
    (hsq : ∀ q, q.Prime → q % 3 = 2 → ¬ q*q ∣ 2^m + 1)
    (L : List ℕ) (hd : L.prod ∣ m) (hL : ∀ p ∈ L, p % 3 ≠ 1) :
    ∃ (k : ℕ) (S : Finset ℕ), k + S.card = L.length ∧
      3^(1+k) ∣ 2^L.prod + 1 ∧
      ∀ q ∈ S, q.Prime ∧ q % 3 = 2 ∧ q ∣ 2^L.prod + 1 := by
  induction L with
  | nil => exact ⟨0, ∅, by simp, by decide, by simp⟩
  | cons p L ih =>
    have htail : L.prod ∣ m := (dvd_mul_left L.prod p).trans hd
    have hp : Odd p := hm.of_dvd_nat ((dvd_mul_right p L.prod).trans hd)
    have ht : Odd L.prod := hm.of_dvd_nat htail
    obtain ⟨k,S,hcard,hpow,hS⟩ := ih htail (fun r hr => hL r (List.mem_cons_of_mem _ hr))
    obtain ⟨Q,hQ,hmod⟩ := exists_quot_mod (z := 2^L.prod) hp
    have eqn : 2^(p :: L).prod + 1 = (2^L.prod + 1)*Q := by
      rw [List.prod_cons, mul_comm p, pow_mul, Nat.add_comm _ 1]
      exact hQ
    have hbase : 3 ∣ 2^L.prod + 1 := three_dvd_two_pow_add_one (Nat.odd_iff.mp ht)
    have hc : Q % 3 = p % 3 := Nat.ModEq.of_dvd hbase hmod
    have hne := hL p (List.mem_cons_self ..)
    by_cases hzero : p % 3 = 0
    · refine ⟨k+1, S, by simp; omega, ?_, ?_⟩
      · rw [eqn, show 1 + (k+1) = (1+k)+1 by omega, pow_succ]
        exact mul_dvd_mul hpow (Nat.dvd_of_mod_eq_zero (hc.trans hzero))
      · intro q hq
        obtain ⟨hq1,hq2,hq3⟩ := hS q hq
        exact ⟨hq1,hq2,hq3.trans (eqn ▸ dvd_mul_right _ _)⟩
    · have htwo : Q % 3 = 2 := hc.trans (by omega)
      obtain ⟨q,hprime,hqQ,hq2⟩ := exists_prime_mod3 Q htwo
      have hnew : q ∉ S := by
        intro hq
        apply hsq q hprime hq2
        apply Dvd.dvd.trans _ (lift_odd hm hd)
        rw [eqn]
        exact mul_dvd_mul (hS q hq).2.2 hqQ
      refine ⟨k, insert q S, by simp [hnew]; omega, ?_, ?_⟩
      · exact hpow.trans (eqn ▸ dvd_mul_right _ _)
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact ⟨hprime,hq2,hqQ.trans (eqn ▸ dvd_mul_left _ _)⟩
        · obtain ⟨hr1,hr2,hr3⟩ := hS r hr
          exact ⟨hr1,hr2,hr3.trans (eqn ▸ dvd_mul_right _ _)⟩

private theorem partition_product (L : List ℕ) :
    (L.filter (fun p => p % 3 != 1)).prod * (L.filter (fun p => p % 3 == 1)).prod = L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    by_cases hp : p % 3 = 1 <;> simp [hp, ih, mul_left_comm, mul_assoc]

private theorem seedModPeriod (a r q : Nat) (hq : 1 < q) (hr : 2 ^ r % q = 1) :
    (2 ^ a + 1) % q = (2 ^ (a % r) + 1) % q := by
  have hpow : 2 ^ a % q = 2 ^ (a % r) % q := by
    conv => lhs; rw [← Nat.mod_add_div a r]
    rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ r), hr, Nat.one_pow,
      Nat.mod_eq_of_lt hq, Nat.mul_one, Nat.mod_mod]
  rw [Nat.add_mod, hpow, ← Nat.add_mod]

private theorem oddSeedExclusion {q r a : Nat} (hq : 1 < q) (hr : 0 < r) (hp : 2 ^ r % q = 1)
    (he : 2 ∣ r) (htab : ∀ k : Fin r, k.val % 2 = 1 → (2 ^ k.val + 1) % q ≠ 0)
    (ha : a % 2 = 1) : ¬ q ∣ 2 ^ a + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, seedModPeriod a r q hq hp]
  exact htab ⟨a % r, Nat.mod_lt a hr⟩ ((Nat.mod_mod_of_dvd a he).trans ha)

private theorem forcedOutsideOddSeed {a : Nat} (ha : a % 2 = 1) (q : Nat)
    (hq : q ∈ [5, 17, 23, 47, 53]) : ¬ q ∣ 2 ^ a + 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact oddSeedExclusion (r := 4) (by decide) (by decide) (by decide) (by decide) (by decide) ha
  · exact oddSeedExclusion (r := 8) (by decide) (by decide) (by decide) (by decide) (by decide) ha
  · exact oddSeedExclusion (r := 22) (by decide) (by decide) (by decide) (by decide) (by decide) ha
  · exact oddSeedExclusion (r := 46) (by decide) (by decide) (by decide) (by decide) (by decide) ha
  · exact oddSeedExclusion (r := 52) (by decide) (by decide) (by decide) (by decide) (by decide) ha


private theorem seedEleven {m : ℕ} (h : ¬ 5 ∣ m) : ¬ 11 ∣ 2^m + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, seedModPeriod m 10 11 (by decide) (by decide)]
  have htab : ∀ k : Fin 10, k.val % 5 ≠ 0 → (2 ^ k.val + 1) % 11 ≠ 0 := by decide
  apply htab ⟨m % 10, Nat.mod_lt _ (by decide)⟩
  simpa [Nat.mod_mod_of_dvd m (by decide : 5 ∣ 10), Nat.dvd_iff_mod_eq_zero] using h

private theorem budget {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : Odd m) (h5 : 5 ∈ P) (h23 : 11 ∈ P ∨ 23 ∈ P)
    (hbranch : 11 ∈ P ∨ 47 ∈ P ∨ 53 ∈ P) :
    (m.primeFactorsList.filter (fun p => p % 3 != 1)).length ≤
      (if 11 ∈ P then (if 5 ∣ m then 6 else 5) else if 53 ∈ P then (if 47 ∈ P then 1 else 2) else 4) := by
  let L := m.primeFactorsList.filter (fun p => p % 3 != 1)
  have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp hm; omega
  have hfac := Nat.prod_primeFactorsList hm0
  have hd : L.prod ∣ m := ⟨_, (partition_product m.primeFactorsList |>.trans hfac).symm⟩
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 11 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hodd : ¬2 ∣ 2^m+1 := by
    have := dvd_pow_self 2 hm0
    omega
  have hsq : ∀ q, q.Prime → q % 3 = 2 → ¬ q*q ∣ 2^m + 1 := by
    intro q hq hr h
    have hqd := (dvd_mul_right q q).trans h
    exact S_sq hP hK E hq (by rintro rfl; exact hodd hqd) (hnz (by omega))
      ((h.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _))
  obtain ⟨k,S,hcard,hpow,hS⟩ := layers hm hsq L hd (by
    intro p hp
    exact bne_iff_ne.mp (List.mem_filter.mp hp).2)
  have hsum := lift_odd hm hd
  have hSP : S ⊆ P := by
    intro q hq
    obtain ⟨hq1,hq2,hq3⟩ := hS q hq
    exact S2 q hq1 (by rintro rfl; exact hodd (hq3.trans hsum)) (hnz (by omega)) (hq3.trans hsum)
  have g67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 67 g67 (by norm_num)
  have g331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (hnz (by norm_num)) 661 g661 (by norm_num)
  have g83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (hnz (by norm_num)) 331 g331 (by norm_num)
  have n83 : 83 ∉ S := fun h => S4 83 (by norm_num) (by norm_num) (hnz (by norm_num))
    ((hS 83 h).2.2.trans hsum) 331 g331 (by norm_num)
  have outside (q : ℕ) (hq : q ∈ [5,17,23,47,53]) : q ∉ S :=
    fun h => forcedOutsideOddSeed (Nat.odd_iff.mp hm) q hq ((hS _ h).2.2.trans hsum)
  have h3S : 3^S.card ∣ ∏ q ∈ S, (q+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => by have := (hS q hq).2.1; omega)
  have count (X : Finset ℕ) (c : ℕ) (hXP : X ⊆ P) (hdisj : Disjoint S X)
      (hcost : 3^c ∣ ∏ q ∈ X, (q+1)) : L.length + c ≤ 10 := by
    by_contra! hgt
    apply budget_kernel3 hP h3P E (Finset.union_subset hSP hXP)
    rw [Finset.prod_union hdisj]
    apply Dvd.dvd.trans (pow_dvd_pow 3 (show 11+1 ≤ (1+k)+(S.card+c) by omega))
    rw [pow_add, pow_add 3 S.card]
    exact mul_dvd_mul (hpow.trans hsum) (mul_dvd_mul h3S hcost)
  have n5 : 5 ∉ S := outside 5 (by decide)
  have n17 : 17 ∉ S := outside 17 (by decide)
  have n23 : 23 ∉ S := outside 23 (by decide)
  have n47 : 47 ∉ S := outside 47 (by decide)
  have n53 : 53 ∉ S := outside 53 (by decide)
  by_cases g11 : 11 ∈ P
  · rw [if_pos g11]
    by_cases hf : 5 ∣ m
    · rw [if_pos hf]
      have hc := count {5, 17, 83} 4
        (by simp [Finset.insert_subset_iff, h5, g17, g83])
        (by simp [n5, n17, n83]) (by decide)
      change L.length ≤ _
      omega
    · rw [if_neg hf]
      have n11 : 11 ∉ S := fun h => seedEleven hf ((hS _ h).2.2.trans hsum)
      have hc := count {5, 17, 83, 11} 5
        (by simp [Finset.insert_subset_iff, h5, g17, g83, g11])
        (by simp [n5, n17, n83, n11]) (by decide)
      change L.length ≤ _
      omega
  · rw [if_neg g11]
    have g23 := h23.resolve_left g11
    by_cases g53 : 53 ∈ P
    · rw [if_pos g53]
      by_cases g47 : 47 ∈ P
      · rw [if_pos g47]
        have hc := count {5, 17, 83, 23, 47, 53} 9
          (by simp [Finset.insert_subset_iff, h5, g17, g83, g23, g47, g53])
          (by simp [n5, n17, n83, n23, n47, n53]) (by decide)
        change L.length ≤ _
        omega
      · rw [if_neg g47]
        have hc := count {5, 17, 83, 23, 53} 8
          (by simp [Finset.insert_subset_iff, h5, g17, g83, g23, g53])
          (by simp [n5, n17, n83, n23, n53]) (by decide)
        change L.length ≤ _
        omega
    · rw [if_neg g53]
      have g47 := (hbranch.resolve_left g11).resolve_right g53
      have hc := count {5, 17, 83, 23, 47} 6
        (by simp [Finset.insert_subset_iff, h5, g17, g83, g23, g47])
        (by simp [n5, n17, n83, n23, n47]) (by decide)
      change L.length ≤ _
      omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({4, 6, 15, 16, 17, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    padicValNat 2 n % 2 = 0 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({4, 6, 15, 16, 17, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    let a := padicValNat 2 n
    a % 2 = 1 →
    (a.primeFactorsList.filter (fun p => p % 3 != 1)).length ≤
      (if 11 ∣ n then (if 5 ∣ a then 6 else 5) else if 53 ∣ n then (if 47 ∣ n then 1 else 2) else 4) →
    (a.primeFactorsList.filter (fun p => p % 3 == 1)).prod ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    (∀ d ∈ ({4, 6, 15, 16, 17, 10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38,
        39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82,
        83, 85, 86, 91, 94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133,
        134, 141, 142, 143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) →
    (11 ∣ n ∨ 23 ∣ n) → (11 ∣ n ∨ 31 ∣ n) → (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) →
    let a := padicValNat 2 n
    a % 2 = 1 →
    (a.primeFactorsList.filter (fun p => p % 3 != 1)).length ≤
      (if 11 ∣ n then (if 5 ∣ a then 6 else 5) else if 53 ∣ n then (if 47 ∣ n then 1 else 2) else 4) →
    ∀ p ∈ a.primeFactorsList, p % 3 = 2 → p ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.H1 := by
  rintro ⟨C, evenBound⟩ ⟨A, productBound⟩ ⟨B, primeBound⟩
  refine ⟨max C ((max 3 B)^6*A), fun n h hrep he sieve forced o23 o31 o47 => ?_⟩
  let a := padicValNat 2 n
  by_cases even : a % 2 = 0
  · exact (evenBound n h hrep he sieve forced o23 o31 o47 even).trans (le_max_left ..)
  have odd : a % 2 = 1 := by omega
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, h3P, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3.setup3 h hrep
  rw [he] at E
  have mem (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : p ∈ P ↔ p ∣ n := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun t => t.1.2.2.1, fun hd => ⟨⟨h2, hp, hd, h.2.ne'⟩, h3⟩⟩
  have m5 := mem 5 (by norm_num) (by decide) (by decide)
  have m11 := mem 11 (by norm_num) (by decide) (by decide)
  have m23 := mem 23 (by norm_num) (by decide) (by decide)
  have m47 := mem 47 (by norm_num) (by decide) (by decide)
  have m53 := mem 53 (by norm_num) (by decide) (by decide)
  have hlen := budget hP h3P E (Nat.odd_iff.mpr odd)
    (m5.mpr (forced 5 (by decide))) ((or_congr m11 m23).mpr o23) ((or_congr m11 (or_congr m47 m53)).mpr o47)
  change _ ≤ (if 11 ∈ P then (if 5 ∣ a then 6 else 5) else if 53 ∈ P then (if 47 ∈ P then 1 else 2) else 4) at hlen
  simp only [m11, m53, m47] at hlen
  have hprod := productBound n h hrep he sieve forced o23 o31 o47 odd hlen
  have hprime := primeBound n h hrep he sieve forced o23 o31 o47 odd hlen
  let L := a.primeFactorsList.filter (fun p => p % 3 != 1)
  have hsix : L.length ≤ 6 := hlen.trans (by split_ifs <;> decide)
  have hmax : ∀ p ∈ L, p ≤ max 3 B := by
    intro p hp
    obtain ⟨hpa,hr⟩ := List.mem_filter.mp hp
    have hne := bne_iff_ne.mp hr
    by_cases ht : p % 3 = 2
    · exact (hprime p hpa ht).trans (le_max_right _ _)
    · have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have h3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactorsList hpa)).mp hd
      omega
  have hb := (List.prod_le_pow_card L _ hmax).trans
    (Nat.pow_le_pow_right (by omega : 0 < max 3 B) hsix)
  apply le_trans _ (le_max_right ..)
  calc
    a = L.prod * (a.primeFactorsList.filter (fun p => p % 3 == 1)).prod :=
      ((partition_product _).trans (Nat.prod_primeFactorsList (by omega))).symm
    _ ≤ (max 3 B)^6*A := Nat.mul_le_mul hb hprod

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R2
