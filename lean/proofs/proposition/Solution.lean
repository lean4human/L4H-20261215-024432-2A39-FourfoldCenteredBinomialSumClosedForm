import Mathlib
import Target

open scoped BigOperators
open Finset

private def w2A39 (n i : ℤ) : ℤ :=
  brentFourfoldBinomial (2 * n) (n + i)

private lemma w2A39_eq_zero_of_lt (n i : ℤ) (h : i < -n) : w2A39 n i = 0 := by
  unfold w2A39 brentFourfoldBinomial
  exact ite_eq_right_iff.mpr (fun hc => by omega)

private lemma w2A39_eq_zero_of_gt (n i : ℤ) (h : n < i) : w2A39 n i = 0 := by
  unfold w2A39 brentFourfoldBinomial
  exact ite_eq_right_iff.mpr (fun hc => by omega)

private lemma w2A39_neg (n i : ℤ) : w2A39 n (-i) = w2A39 n i := by
  unfold w2A39 brentFourfoldBinomial
  by_cases h : 0 ≤ n + i ∧ n + i ≤ 2 * n
  · have h' : 0 ≤ n + -i ∧ n + -i ≤ 2 * n := by omega
    rw [ite_eq_left h', ite_eq_left h]
    congr 1
    have hle : (n + i).toNat ≤ (2 * n).toNat := by omega
    have hsub : (2 * n).toNat - (n + i).toNat = (n + -i).toNat := by omega
    rw [← hsub, Nat.choose_symm hle]
  · have h' : ¬ (0 ≤ n + -i ∧ n + -i ≤ 2 * n) := by omega
    rw [ite_eq_right h', ite_eq_right h]

private lemma w2A39_recurrence (n i : ℤ) (hn : 0 ≤ n) :
    (n + i + 1) * w2A39 n (i + 1) = (n - i) * w2A39 n i := by
  unfold w2A39 brentFourfoldBinomial
  by_cases h1 : i < -n - 1
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  · by_cases h2 : i = -n - 1
    · subst h2
      have hneg : ¬ (0 ≤ n + (-n - 1) ∧ n + (-n - 1) ≤ 2 * n) := by omega
      rw [ite_eq_right hneg]
      ring
    · by_cases h3 : i < n
      · have ha : 0 ≤ n + (i + 1) ∧ n + (i + 1) ≤ 2 * n := by omega
        have hb : 0 ≤ n + i ∧ n + i ≤ 2 * n := by omega
        rw [ite_eq_left ha, ite_eq_left hb]
        set m : ℕ := (2 * n).toNat
        set k : ℕ := (n + i).toNat
        have hm : (m : ℤ) = 2 * n := by omega
        have hk : (k : ℤ) = n + i := by omega
        have hk1 : (n + (i + 1)).toNat = k + 1 := by omega
        rw [hk1]
        have hnat : (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k := by
          have := Nat.choose_succ_right_eq m k
          linarith
        have hkm : k ≤ m := by omega
        have hcast : ((k + 1 : ℕ) : ℤ) * (Nat.choose m (k + 1) : ℤ) =
            ((m - k : ℕ) : ℤ) * (Nat.choose m k : ℤ) := by
          exact_mod_cast hnat
        have hmk : ((m - k : ℕ) : ℤ) = n - i := by omega
        have hk1z : ((k + 1 : ℕ) : ℤ) = n + i + 1 := by omega
        rw [hk1z, hmk] at hcast
        exact hcast
      · by_cases h4 : i = n
        · rw [h4]
          have hneg : ¬ (0 ≤ n + (n + 1) ∧ n + (n + 1) ≤ 2 * n) := by omega
          rw [ite_eq_right hneg]
          ring
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; ring

private lemma binom_ratio_2A39 (n : ℤ) (hn : 3 ≤ n) :
    4 * (2 * n - 1) * (2 * n - 3) * brentFourfoldBinomial (2 * n - 4) (n - 1) =
      n * (n - 2) * brentFourfoldBinomial (2 * n) n := by
  unfold brentFourfoldBinomial
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  set m : ℕ := n.toNat
  have hm : (m : ℤ) = n := by omega
  have hm3 : 3 ≤ m := by omega
  have h1 : (2 * n - 4).toNat = 2 * m - 4 := by omega
  have h2 : (n - 1).toNat = m - 1 := by omega
  have h3 : (2 * n).toNat = 2 * m := by omega
  rw [h1, h2, h3]
  have hnat : 4 * (2 * m - 1) * (2 * m - 3) * Nat.choose (2 * m - 4) (m - 1) =
      m * (m - 2) * Nat.choose (2 * m) m := by
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (show m - 1 ≤ 2 * m - 4 by omega)
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    have hsub1 : 2 * m - 4 - (m - 1) = m - 3 := by omega
    have hsub2 : 2 * m - m = m := by omega
    rw [hsub1] at hfac1
    rw [hsub2] at hfac2
    have hf2m : (2 * m).factorial =
        (2 * m) * (2 * m - 1) * (2 * m - 2) * (2 * m - 3) * (2 * m - 4).factorial := by
      have hgen : ∀ k, (k + 4).factorial = (k + 4) * (k + 3) * (k + 2) * (k + 1) * k.factorial := by
        intro k; simp only [Nat.factorial_succ]; ring
      have h := hgen (2 * m - 4)
      rw [show 2 * m - 4 + 4 = 2 * m by omega,
          show 2 * m - 4 + 3 = 2 * m - 1 by omega,
          show 2 * m - 4 + 2 = 2 * m - 2 by omega,
          show 2 * m - 4 + 1 = 2 * m - 3 by omega] at h
      exact h
    have hfm : m.factorial = m * (m - 1).factorial := by
      have h := Nat.factorial_succ (m - 1)
      rw [show m - 1 + 1 = m by omega] at h
      exact h
    have hfm1 : (m - 1).factorial = (m - 1) * (m - 2) * (m - 3).factorial := by
      have hgen : ∀ k, (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
        intro k; simp only [Nat.factorial_succ]; ring
      have h := hgen (m - 3)
      rw [show m - 3 + 2 = m - 1 by omega, show m - 3 + 1 = m - 2 by omega] at h
      exact h
    have h2m2 : 2 * m - 2 = 2 * (m - 1) := by omega
    have hpos : 0 < m.factorial * m.factorial := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hmul :
        (4 * (2 * m - 1) * (2 * m - 3) * Nat.choose (2 * m - 4) (m - 1)) * (m.factorial * m.factorial) =
        (m * (m - 2) * Nat.choose (2 * m) m) * (m.factorial * m.factorial) := by
      calc
        (4 * (2 * m - 1) * (2 * m - 3) * Nat.choose (2 * m - 4) (m - 1)) * (m.factorial * m.factorial)
            = 4 * (2 * m - 1) * (2 * m - 3) * m * m * (m - 1) * (m - 2) *
                (Nat.choose (2 * m - 4) (m - 1) * (m - 1).factorial * (m - 3).factorial) := by
              rw [hfm, hfm1]; ring
        _ = 4 * (2 * m - 1) * (2 * m - 3) * m * m * (m - 1) * (m - 2) * (2 * m - 4).factorial := by
              rw [hfac1]
        _ = m * (m - 2) * ((2 * m) * (2 * m - 1) * (2 * (m - 1)) * (2 * m - 3) * (2 * m - 4).factorial) := by
              ring
        _ = m * (m - 2) * (2 * m).factorial := by
              rw [← h2m2, ← hf2m]
        _ = m * (m - 2) * (Nat.choose (2 * m) m * m.factorial * m.factorial) := by
              rw [← hfac2]
        _ = (m * (m - 2) * Nat.choose (2 * m) m) * (m.factorial * m.factorial) := by
              ring
    exact hmul
  have hcast :
      ((4 * (2 * m - 1) * (2 * m - 3) * Nat.choose (2 * m - 4) (m - 1) : ℕ) : ℤ) =
      ((m * (m - 2) * Nat.choose (2 * m) m : ℕ) : ℤ) := by
    exact_mod_cast hnat
  push_cast at hcast
  have h2m1 : ((2 * m - 1 : ℕ) : ℤ) = 2 * n - 1 := by omega
  have h2m3 : ((2 * m - 3 : ℕ) : ℤ) = 2 * n - 3 := by omega
  have hm2 : ((m - 2 : ℕ) : ℤ) = n - 2 := by omega
  rw [h2m1, h2m3, hm2, hm] at hcast
  exact hcast

private lemma sum_eq_zero_of_le_two (n : ℤ) (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    brentFourfoldSum n = 0 := by
  unfold brentFourfoldSum
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
    Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun l hl => ?_
  have hsq : ∀ x ∈ Icc (-n) n, x ^ 2 = 0 ∨ x ^ 2 = 1 ∨ x ^ 2 = 4 := by
    intro x hx
    rw [mem_Icc] at hx
    have : x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hwi : brentFourfoldWeight i j k l = 0 := by
    unfold brentFourfoldWeight
    rcases hsq i hi with h1 | h1 | h1 <;>
    rcases hsq j hj with h2 | h2 | h2 <;>
    rcases hsq k hk with h3 | h3 | h3 <;>
    rcases hsq l hl with h4 | h4 | h4 <;>
    simp [h1, h2, h3, h4]
  rw [hwi, mul_zero]

private def minor2_2A39 (f g : ℤ → ℤ) (i j : ℤ) : ℤ :=
  f i * g j - g i * f j

private def det4_2A39 (f0 f1 f2 f3 : ℤ → ℤ) (i j k l : ℤ) : ℤ :=
  minor2_2A39 f0 f1 i j * minor2_2A39 f2 f3 k l
  - minor2_2A39 f0 f2 i j * minor2_2A39 f1 f3 k l
  + minor2_2A39 f0 f3 i j * minor2_2A39 f1 f2 k l
  + minor2_2A39 f1 f2 i j * minor2_2A39 f0 f3 k l
  - minor2_2A39 f1 f3 i j * minor2_2A39 f0 f2 k l
  + minor2_2A39 f2 f3 i j * minor2_2A39 f0 f1 k l

private def q0_2A39 (_n _i : ℤ) : ℤ := 1
private def q1_2A39 (n i : ℤ) : ℤ := -4 * i ^ 2 + 2 * n
private def q2_2A39 (n i : ℤ) : ℤ := -4 * i ^ 4 + (6 * n - 2) * i ^ 2
private def q3_2A39 (n i : ℤ) : ℤ := -4 * i ^ 6 + (10 * n - 8) * i ^ 4 + 2 * n * i ^ 2

private def V2A39 (i j k l : ℤ) : ℤ :=
  (j ^ 2 - i ^ 2) * (k ^ 2 - i ^ 2) * (l ^ 2 - i ^ 2) *
    (k ^ 2 - j ^ 2) * (l ^ 2 - j ^ 2) * (l ^ 2 - k ^ 2)

private lemma det4_q_2A39 (n i j k l : ℤ) :
    det4_2A39 (q0_2A39 n) (q1_2A39 n) (q2_2A39 n) (q3_2A39 n) i j k l =
      (-64) * V2A39 i j k l := by
  simp only [det4_2A39, minor2_2A39, q0_2A39, q1_2A39, q2_2A39, q3_2A39, V2A39]
  ring

private lemma abs_V2A39 (i j k l : ℤ) : |V2A39 i j k l| = brentFourfoldWeight i j k l := by
  unfold V2A39 brentFourfoldWeight
  congr 1
  ring

private def pairsLT_2A39 (n : ℤ) : Finset (ℤ × ℤ) :=
  (Icc (-n) n ×ˢ Icc (-n) n).filter (fun p => p.1 ^ 2 < p.2 ^ 2)

private def Q2A39 (n : ℤ) (f g : ℤ → ℤ) : ℤ :=
  ∑ p ∈ pairsLT_2A39 n, w2A39 n p.1 * w2A39 n p.2 * minor2_2A39 f g p.1 p.2

private lemma sum_det4_pairsLT (n : ℤ) (f0 f1 f2 f3 : ℤ → ℤ) :
    ∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
      w2A39 n p.1 * w2A39 n p.2 * w2A39 n r.1 * w2A39 n r.2 *
        det4_2A39 f0 f1 f2 f3 p.1 p.2 r.1 r.2 =
    2 * (Q2A39 n f0 f1 * Q2A39 n f2 f3 -
         Q2A39 n f0 f2 * Q2A39 n f1 f3 +
         Q2A39 n f0 f3 * Q2A39 n f1 f2) := by
  have hprod : ∀ a b c d : ℤ → ℤ,
      ∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
        (w2A39 n p.1 * w2A39 n p.2 * minor2_2A39 a b p.1 p.2) *
        (w2A39 n r.1 * w2A39 n r.2 * minor2_2A39 c d r.1 r.2) =
      Q2A39 n a b * Q2A39 n c d := by
    intro a b c d
    unfold Q2A39
    rw [Finset.sum_mul_sum]
  have hrew : ∀ p r : ℤ × ℤ,
      w2A39 n p.1 * w2A39 n p.2 * w2A39 n r.1 * w2A39 n r.2 *
        det4_2A39 f0 f1 f2 f3 p.1 p.2 r.1 r.2 =
      (w2A39 n p.1 * w2A39 n p.2 * minor2_2A39 f0 f1 p.1 p.2) *
        (w2A39 n r.1 * w2A39 n r.2 * minor2_2A39 f2 f3 r.1 r.2)
      - (w2A39 n p.1 * w2A39 n p.2 * minor2_2A39 f0 f2 p.1 p.2) *
        (w2A39 n r.1 * w2A39 n r.2 * minor2_2A39 f1 f3 r.1 r.2)
      + (w2A39 n p.1 * w2A39 n p.2 * minor2_2A39 f0 f3 p.1 p.2) *
        (w2A39 n r.1 * w2A39 n r.2 * minor2_2A39 f1 f2 r.1 r.2)
      + (w2A39 n p.1 * w2A39 n p.2 * minor2_2A39 f1 f2 p.1 p.2) *
        (w2A39 n r.1 * w2A39 n r.2 * minor2_2A39 f0 f3 r.1 r.2)
      - (w2A39 n p.1 * w2A39 n p.2 * minor2_2A39 f1 f3 p.1 p.2) *
        (w2A39 n r.1 * w2A39 n r.2 * minor2_2A39 f0 f2 r.1 r.2)
      + (w2A39 n p.1 * w2A39 n p.2 * minor2_2A39 f2 f3 p.1 p.2) *
        (w2A39 n r.1 * w2A39 n r.2 * minor2_2A39 f0 f1 r.1 r.2) := by
    intro p r
    unfold det4_2A39
    ring
  simp_rw [hrew]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hprod]
  ring

private lemma sum_sq_symm_2A39 (n : ℤ) (g : ℤ → ℤ → ℤ)
    (hsym : ∀ i j, g j i = g i j)
    (hdiag : ∀ i j, i ^ 2 = j ^ 2 → g i j = 0) :
    ∑ i ∈ Icc (-n) n, ∑ j ∈ Icc (-n) n, g i j =
      2 * ∑ p ∈ pairsLT_2A39 n, g p.1 p.2 := by
  rw [← Finset.sum_product']
  set S := Icc (-n) n ×ˢ Icc (-n) n
  have hpart :
      ∑ p ∈ S, g p.1 p.2 =
      ∑ p ∈ S.filter (fun p => p.1 ^ 2 < p.2 ^ 2), g p.1 p.2 +
      ∑ p ∈ S.filter (fun p => p.2 ^ 2 < p.1 ^ 2), g p.1 p.2 := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun p => p.1 ^ 2 < p.2 ^ 2)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun p => ¬ p.1 ^ 2 < p.2 ^ 2))
      (fun p => p.2 ^ 2 < p.1 ^ 2)]
    have hzero : ∑ p ∈ (S.filter (fun p => ¬ p.1 ^ 2 < p.2 ^ 2)).filter
        (fun p => ¬ p.2 ^ 2 < p.1 ^ 2), g p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [mem_filter] at hp
      exact hdiag p.1 p.2 (by omega)
    rw [hzero, add_zero]
    congr 1
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩
  have hswap :
      ∑ p ∈ S.filter (fun p => p.2 ^ 2 < p.1 ^ 2), g p.1 p.2 =
      ∑ p ∈ S.filter (fun p => p.1 ^ 2 < p.2 ^ 2), g p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [S, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _
      exact hsym p.2 p.1
  rw [hpart, hswap, two_mul]
  rfl

private def W4_2A39 (n i j k l : ℤ) : ℤ :=
  w2A39 n i * w2A39 n j * w2A39 n k * w2A39 n l

private def ordered4_2A39 (n : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((Icc (-n) n ×ˢ Icc (-n) n) ×ˢ (Icc (-n) n ×ˢ Icc (-n) n)).filter
    (fun q => q.1.1 ^ 2 < q.1.2 ^ 2 ∧ q.1.2 ^ 2 < q.2.1 ^ 2 ∧ q.2.1 ^ 2 < q.2.2 ^ 2)

private lemma six_order_split_2A39 (n : ℤ) (f : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ)
    (htie : ∀ q ∈ pairsLT_2A39 n ×ˢ pairsLT_2A39 n,
      (q.1.1 ^ 2 = q.2.1 ^ 2 ∨ q.1.1 ^ 2 = q.2.2 ^ 2 ∨
       q.1.2 ^ 2 = q.2.1 ^ 2 ∨ q.1.2 ^ 2 = q.2.2 ^ 2) → f q = 0) :
    let U := pairsLT_2A39 n ×ˢ pairsLT_2A39 n
    ∑ q ∈ U, f q =
      ∑ q ∈ U.filter (fun q => q.1.2 ^ 2 < q.2.1 ^ 2), f q +
      ∑ q ∈ U.filter (fun q => q.1.1 ^ 2 < q.2.1 ^ 2 ∧ q.2.1 ^ 2 < q.1.2 ^ 2 ∧ q.1.2 ^ 2 < q.2.2 ^ 2), f q +
      ∑ q ∈ U.filter (fun q => q.1.1 ^ 2 < q.2.1 ^ 2 ∧ q.2.2 ^ 2 < q.1.2 ^ 2), f q +
      ∑ q ∈ U.filter (fun q => q.2.1 ^ 2 < q.1.1 ^ 2 ∧ q.1.2 ^ 2 < q.2.2 ^ 2), f q +
      ∑ q ∈ U.filter (fun q => q.2.1 ^ 2 < q.1.1 ^ 2 ∧ q.1.1 ^ 2 < q.2.2 ^ 2 ∧ q.2.2 ^ 2 < q.1.2 ^ 2), f q +
      ∑ q ∈ U.filter (fun q => q.2.2 ^ 2 < q.1.1 ^ 2), f q := by
  intro U
  set U1 := U.filter (fun q => q.1.2 ^ 2 < q.2.1 ^ 2)
  set U2 := U.filter (fun q => q.1.1 ^ 2 < q.2.1 ^ 2 ∧ q.2.1 ^ 2 < q.1.2 ^ 2 ∧ q.1.2 ^ 2 < q.2.2 ^ 2)
  set U3 := U.filter (fun q => q.1.1 ^ 2 < q.2.1 ^ 2 ∧ q.2.2 ^ 2 < q.1.2 ^ 2)
  set U4 := U.filter (fun q => q.2.1 ^ 2 < q.1.1 ^ 2 ∧ q.1.2 ^ 2 < q.2.2 ^ 2)
  set U5 := U.filter (fun q => q.2.1 ^ 2 < q.1.1 ^ 2 ∧ q.1.1 ^ 2 < q.2.2 ^ 2 ∧ q.2.2 ^ 2 < q.1.2 ^ 2)
  set U6 := U.filter (fun q => q.2.2 ^ 2 < q.1.1 ^ 2)
  have hUeq : ∀ q ∈ U,
      f q = (if q ∈ U1 then f q else 0) + (if q ∈ U2 then f q else 0) +
            (if q ∈ U3 then f q else 0) + (if q ∈ U4 then f q else 0) +
            (if q ∈ U5 then f q else 0) + (if q ∈ U6 then f q else 0) := by
    intro q hq
    have hq' := hq
    simp only [U, pairsLT_2A39, mem_product, mem_filter] at hq'
    have h12 : q.1.1 ^ 2 < q.1.2 ^ 2 := hq'.1.2
    have h34 : q.2.1 ^ 2 < q.2.2 ^ 2 := hq'.2.2
    by_cases ht : q.1.1 ^ 2 = q.2.1 ^ 2 ∨ q.1.1 ^ 2 = q.2.2 ^ 2 ∨
        q.1.2 ^ 2 = q.2.1 ^ 2 ∨ q.1.2 ^ 2 = q.2.2 ^ 2
    · rw [htie q hq ht]; simp
    · simp only [U1, U2, U3, U4, U5, U6, mem_filter, hq, true_and]
      set a := q.1.1 ^ 2
      set b := q.1.2 ^ 2
      set c := q.2.1 ^ 2
      set d := q.2.2 ^ 2
      have hcases : (b < c) ∨ (a < c ∧ c < b ∧ b < d) ∨ (a < c ∧ d < b) ∨
          (c < a ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) ∨ (d < a) := by omega
      rcases hcases with hc | hc | hc | hc | hc | hc
      · rw [ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc, ite_eq_right (by omega)]; ring
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hc]; ring
  calc
    ∑ q ∈ U, f q
        = ∑ q ∈ U, ((if q ∈ U1 then f q else 0) + (if q ∈ U2 then f q else 0) +
            (if q ∈ U3 then f q else 0) + (if q ∈ U4 then f q else 0) +
            (if q ∈ U5 then f q else 0) + (if q ∈ U6 then f q else 0)) :=
          Finset.sum_congr rfl hUeq
    _ = ∑ q ∈ U1, f q + ∑ q ∈ U2, f q + ∑ q ∈ U3, f q +
        ∑ q ∈ U4, f q + ∑ q ∈ U5, f q + ∑ q ∈ U6, f q := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
          have hf : ∀ (A : Finset ((ℤ × ℤ) × (ℤ × ℤ))), A ⊆ U → U.filter (· ∈ A) = A := by
            intro A hA; ext x; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hA h, h⟩⟩
          rw [hf U1 (filter_subset _ _), hf U2 (filter_subset _ _), hf U3 (filter_subset _ _),
              hf U4 (filter_subset _ _), hf U5 (filter_subset _ _), hf U6 (filter_subset _ _)]

private lemma ordered4_pos_2A39 (n : ℤ) (q : (ℤ × ℤ) × (ℤ × ℤ)) (hq : q ∈ ordered4_2A39 n) :
    brentFourfoldWeight q.1.1 q.1.2 q.2.1 q.2.2 = V2A39 q.1.1 q.1.2 q.2.1 q.2.2 := by
  rw [← abs_V2A39]
  simp only [ordered4_2A39, mem_filter] at hq
  rcases hq.2 with ⟨h1, h2, h3⟩
  apply abs_of_nonneg
  unfold V2A39
  have d1 : 0 ≤ q.1.2 ^ 2 - q.1.1 ^ 2 := by omega
  have d2 : 0 ≤ q.2.1 ^ 2 - q.1.1 ^ 2 := by omega
  have d3 : 0 ≤ q.2.2 ^ 2 - q.1.1 ^ 2 := by omega
  have d4 : 0 ≤ q.2.1 ^ 2 - q.1.2 ^ 2 := by omega
  have d5 : 0 ≤ q.2.2 ^ 2 - q.1.2 ^ 2 := by omega
  have d6 : 0 ≤ q.2.2 ^ 2 - q.2.1 ^ 2 := by omega
  positivity

private lemma six_order_V_2A39 (n : ℤ) :
    ∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
      W4_2A39 n p.1 p.2 r.1 r.2 * V2A39 p.1 p.2 r.1 r.2 =
    2 * ∑ q ∈ ordered4_2A39 n, W4_2A39 n q.1.1 q.1.2 q.2.1 q.2.2 *
      V2A39 q.1.1 q.1.2 q.2.1 q.2.2 := by
  set U := pairsLT_2A39 n ×ˢ pairsLT_2A39 n
  set O := ordered4_2A39 n
  set gV : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ :=
    fun q => W4_2A39 n q.1.1 q.1.2 q.2.1 q.2.2 * V2A39 q.1.1 q.1.2 q.2.1 q.2.2
  have hmemU : ∀ q : (ℤ × ℤ) × (ℤ × ℤ), q ∈ U ↔
      q.1.1 ∈ Icc (-n) n ∧ q.1.2 ∈ Icc (-n) n ∧ q.2.1 ∈ Icc (-n) n ∧ q.2.2 ∈ Icc (-n) n ∧
      q.1.1 ^ 2 < q.1.2 ^ 2 ∧ q.2.1 ^ 2 < q.2.2 ^ 2 := by
    intro q; simp only [U, pairsLT_2A39, mem_product, mem_filter]; tauto
  have hmemO : ∀ q : (ℤ × ℤ) × (ℤ × ℤ), q ∈ O ↔
      q.1.1 ∈ Icc (-n) n ∧ q.1.2 ∈ Icc (-n) n ∧ q.2.1 ∈ Icc (-n) n ∧ q.2.2 ∈ Icc (-n) n ∧
      q.1.1 ^ 2 < q.1.2 ^ 2 ∧ q.1.2 ^ 2 < q.2.1 ^ 2 ∧ q.2.1 ^ 2 < q.2.2 ^ 2 := by
    intro q; simp only [O, ordered4_2A39, mem_filter, mem_product]; tauto
  have htieV : ∀ q ∈ U, (q.1.1 ^ 2 = q.2.1 ^ 2 ∨ q.1.1 ^ 2 = q.2.2 ^ 2 ∨
      q.1.2 ^ 2 = q.2.1 ^ 2 ∨ q.1.2 ^ 2 = q.2.2 ^ 2) → gV q = 0 := by
    intro q _ ht; simp only [gV, V2A39]; rcases ht with h | h | h | h <;> simp [h]
  have h1 : ∑ q ∈ U.filter (fun q => q.1.2 ^ 2 < q.2.1 ^ 2), gV q = ∑ q ∈ O, gV q := by
    congr 1; ext q; rw [mem_filter, hmemU, hmemO]; tauto
  have h2 : ∑ q ∈ U.filter (fun q => q.1.1 ^ 2 < q.2.1 ^ 2 ∧ q.2.1 ^ 2 < q.1.2 ^ 2 ∧ q.1.2 ^ 2 < q.2.2 ^ 2), gV q =
      -(∑ q ∈ O, gV q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h1, h3, h2, h4, by omega, by omega⟩, by omega, by omega, by omega⟩
    · intro q _; simp only [gV, W4_2A39, V2A39]; ring
  have h3 : ∑ q ∈ U.filter (fun q => q.1.1 ^ 2 < q.2.1 ^ 2 ∧ q.2.2 ^ 2 < q.1.2 ^ 2), gV q = ∑ q ∈ O, gV q := by
    refine Finset.sum_bij (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.1.1, q.2.2), (q.1.2, q.2.1)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h1, h4, h2, h3, by omega, by omega⟩, by omega, by omega⟩
    · intro q _; simp only [gV, W4_2A39, V2A39]; ring
  have h4 : ∑ q ∈ U.filter (fun q => q.2.1 ^ 2 < q.1.1 ^ 2 ∧ q.1.2 ^ 2 < q.2.2 ^ 2), gV q = ∑ q ∈ O, gV q := by
    refine Finset.sum_bij (fun q _ => ((q.2.1, q.1.1), (q.1.2, q.2.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.1.2, q.2.1), (q.1.1, q.2.2)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h2, h3, h1, h4, by omega, by omega⟩, by omega, by omega⟩
    · intro q _; simp only [gV, W4_2A39, V2A39]; ring
  have h5 : ∑ q ∈ U.filter (fun q => q.2.1 ^ 2 < q.1.1 ^ 2 ∧ q.1.1 ^ 2 < q.2.2 ^ 2 ∧ q.2.2 ^ 2 < q.1.2 ^ 2), gV q =
      -(∑ q ∈ O, gV q) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q _ => ((q.2.1, q.1.1), (q.2.2, q.1.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.1.2, q.2.2), (q.1.1, q.2.1)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h2, h4, h1, h3, by omega, by omega⟩, by omega, by omega, by omega⟩
    · intro q _; simp only [gV, W4_2A39, V2A39]; ring
  have h6 : ∑ q ∈ U.filter (fun q => q.2.2 ^ 2 < q.1.1 ^ 2), gV q = ∑ q ∈ O, gV q := by
    refine Finset.sum_bij (fun q _ => ((q.2.1, q.2.2), (q.1.1, q.1.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.2.1, q.2.2), (q.1.1, q.1.2)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h3, h4, h1, h2, by omega, by omega⟩, by omega⟩
    · intro q _; simp only [gV, W4_2A39, V2A39]; ring
  rw [← Finset.sum_product']
  change ∑ q ∈ U, gV q = 2 * ∑ q ∈ O, gV q
  rw [six_order_split_2A39 n gV htieV, h1, h2, h3, h4, h5, h6]
  ring

private lemma six_order_A_2A39 (n : ℤ) :
    ∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
      W4_2A39 n p.1 p.2 r.1 r.2 * brentFourfoldWeight p.1 p.2 r.1 r.2 =
    6 * ∑ q ∈ ordered4_2A39 n, W4_2A39 n q.1.1 q.1.2 q.2.1 q.2.2 *
      V2A39 q.1.1 q.1.2 q.2.1 q.2.2 := by
  set U := pairsLT_2A39 n ×ˢ pairsLT_2A39 n
  set O := ordered4_2A39 n
  set gV : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ :=
    fun q => W4_2A39 n q.1.1 q.1.2 q.2.1 q.2.2 * V2A39 q.1.1 q.1.2 q.2.1 q.2.2
  set gA : ((ℤ × ℤ) × (ℤ × ℤ)) → ℤ :=
    fun q => W4_2A39 n q.1.1 q.1.2 q.2.1 q.2.2 * brentFourfoldWeight q.1.1 q.1.2 q.2.1 q.2.2
  have hmemU : ∀ q : (ℤ × ℤ) × (ℤ × ℤ), q ∈ U ↔
      q.1.1 ∈ Icc (-n) n ∧ q.1.2 ∈ Icc (-n) n ∧ q.2.1 ∈ Icc (-n) n ∧ q.2.2 ∈ Icc (-n) n ∧
      q.1.1 ^ 2 < q.1.2 ^ 2 ∧ q.2.1 ^ 2 < q.2.2 ^ 2 := by
    intro q; simp only [U, pairsLT_2A39, mem_product, mem_filter]; tauto
  have hmemO : ∀ q : (ℤ × ℤ) × (ℤ × ℤ), q ∈ O ↔
      q.1.1 ∈ Icc (-n) n ∧ q.1.2 ∈ Icc (-n) n ∧ q.2.1 ∈ Icc (-n) n ∧ q.2.2 ∈ Icc (-n) n ∧
      q.1.1 ^ 2 < q.1.2 ^ 2 ∧ q.1.2 ^ 2 < q.2.1 ^ 2 ∧ q.2.1 ^ 2 < q.2.2 ^ 2 := by
    intro q; simp only [O, ordered4_2A39, mem_filter, mem_product]; tauto
  have htieA : ∀ q ∈ U, (q.1.1 ^ 2 = q.2.1 ^ 2 ∨ q.1.1 ^ 2 = q.2.2 ^ 2 ∨
      q.1.2 ^ 2 = q.2.1 ^ 2 ∨ q.1.2 ^ 2 = q.2.2 ^ 2) → gA q = 0 := by
    intro q _ ht; simp only [gA, ← abs_V2A39, V2A39]; rcases ht with h | h | h | h <;> simp [h]
  have h1 : ∑ q ∈ U.filter (fun q => q.1.2 ^ 2 < q.2.1 ^ 2), gA q = ∑ q ∈ O, gV q := by
    have : U.filter (fun q => q.1.2 ^ 2 < q.2.1 ^ 2) = O := by ext q; rw [mem_filter, hmemU, hmemO]; tauto
    rw [this]; exact Finset.sum_congr rfl fun q hq => by simp only [gA, gV, ordered4_pos_2A39 n q hq]
  have h2 : ∑ q ∈ U.filter (fun q => q.1.1 ^ 2 < q.2.1 ^ 2 ∧ q.2.1 ^ 2 < q.1.2 ^ 2 ∧ q.1.2 ^ 2 < q.2.2 ^ 2), gA q =
      ∑ q ∈ O, gV q := by
    refine Finset.sum_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h1, h3, h2, h4, by omega, by omega⟩, by omega, by omega, by omega⟩
    · intro q hq
      have hq' : ((q.1.1, q.2.1), (q.1.2, q.2.2)) ∈ O := by rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
      simp only [gA, gV]; rw [← ordered4_pos_2A39 n _ hq']; simp only [W4_2A39, ← abs_V2A39, V2A39]
      have hneg :
          (q.1.2 ^ 2 - q.1.1 ^ 2) * (q.2.1 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.1 ^ 2) *
          (q.2.1 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.2.1 ^ 2) =
          -((q.2.1 ^ 2 - q.1.1 ^ 2) * (q.1.2 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.1 ^ 2) *
          (q.1.2 ^ 2 - q.2.1 ^ 2) * (q.2.2 ^ 2 - q.2.1 ^ 2) * (q.2.2 ^ 2 - q.1.2 ^ 2)) := by ring
      rw [hneg, abs_neg]; ring
  have h3 : ∑ q ∈ U.filter (fun q => q.1.1 ^ 2 < q.2.1 ^ 2 ∧ q.2.2 ^ 2 < q.1.2 ^ 2), gA q = ∑ q ∈ O, gV q := by
    refine Finset.sum_bij (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.1.1, q.2.2), (q.1.2, q.2.1)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h1, h4, h2, h3, by omega, by omega⟩, by omega, by omega⟩
    · intro q hq
      have hq' : ((q.1.1, q.2.1), (q.2.2, q.1.2)) ∈ O := by rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
      simp only [gA, gV]; rw [← ordered4_pos_2A39 n _ hq']; simp only [W4_2A39, ← abs_V2A39, V2A39]
      have heq :
          (q.1.2 ^ 2 - q.1.1 ^ 2) * (q.2.1 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.1 ^ 2) *
          (q.2.1 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.2.1 ^ 2) =
          (q.2.1 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.1 ^ 2) * (q.1.2 ^ 2 - q.1.1 ^ 2) *
          (q.2.2 ^ 2 - q.2.1 ^ 2) * (q.1.2 ^ 2 - q.2.1 ^ 2) * (q.1.2 ^ 2 - q.2.2 ^ 2) := by ring
      rw [heq]; ring
  have h4 : ∑ q ∈ U.filter (fun q => q.2.1 ^ 2 < q.1.1 ^ 2 ∧ q.1.2 ^ 2 < q.2.2 ^ 2), gA q = ∑ q ∈ O, gV q := by
    refine Finset.sum_bij (fun q _ => ((q.2.1, q.1.1), (q.1.2, q.2.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.1.2, q.2.1), (q.1.1, q.2.2)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h2, h3, h1, h4, by omega, by omega⟩, by omega, by omega⟩
    · intro q hq
      have hq' : ((q.2.1, q.1.1), (q.1.2, q.2.2)) ∈ O := by rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
      simp only [gA, gV]; rw [← ordered4_pos_2A39 n _ hq']; simp only [W4_2A39, ← abs_V2A39, V2A39]
      have heq :
          (q.1.2 ^ 2 - q.1.1 ^ 2) * (q.2.1 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.1 ^ 2) *
          (q.2.1 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.2.1 ^ 2) =
          (q.1.1 ^ 2 - q.2.1 ^ 2) * (q.1.2 ^ 2 - q.2.1 ^ 2) * (q.2.2 ^ 2 - q.2.1 ^ 2) *
          (q.1.2 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.2 ^ 2) := by ring
      rw [heq]; ring
  have h5 : ∑ q ∈ U.filter (fun q => q.2.1 ^ 2 < q.1.1 ^ 2 ∧ q.1.1 ^ 2 < q.2.2 ^ 2 ∧ q.2.2 ^ 2 < q.1.2 ^ 2), gA q =
      ∑ q ∈ O, gV q := by
    refine Finset.sum_bij (fun q _ => ((q.2.1, q.1.1), (q.2.2, q.1.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.1.2, q.2.2), (q.1.1, q.2.1)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h2, h4, h1, h3, by omega, by omega⟩, by omega, by omega, by omega⟩
    · intro q hq
      have hq' : ((q.2.1, q.1.1), (q.2.2, q.1.2)) ∈ O := by rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
      simp only [gA, gV]; rw [← ordered4_pos_2A39 n _ hq']; simp only [W4_2A39, ← abs_V2A39, V2A39]
      have hneg :
          (q.1.2 ^ 2 - q.1.1 ^ 2) * (q.2.1 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.1 ^ 2) *
          (q.2.1 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.2.1 ^ 2) =
          -((q.1.1 ^ 2 - q.2.1 ^ 2) * (q.2.2 ^ 2 - q.2.1 ^ 2) * (q.1.2 ^ 2 - q.2.1 ^ 2) *
          (q.2.2 ^ 2 - q.1.1 ^ 2) * (q.1.2 ^ 2 - q.1.1 ^ 2) * (q.1.2 ^ 2 - q.2.2 ^ 2)) := by ring
      rw [hneg, abs_neg]; ring
  have h6 : ∑ q ∈ U.filter (fun q => q.2.2 ^ 2 < q.1.1 ^ 2), gA q = ∑ q ∈ O, gV q := by
    refine Finset.sum_bij (fun q _ => ((q.2.1, q.2.2), (q.1.1, q.1.2))) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; ext <;> tauto
    · intro q hq; rcases (hmemO q).1 hq with ⟨h1, h2, h3, h4, h12, h23, h34⟩
      refine ⟨((q.2.1, q.2.2), (q.1.1, q.1.2)), ?_, rfl⟩
      rw [mem_filter, hmemU]; dsimp only; exact ⟨⟨h3, h4, h1, h2, by omega, by omega⟩, by omega⟩
    · intro q hq
      have hq' : ((q.2.1, q.2.2), (q.1.1, q.1.2)) ∈ O := by rw [mem_filter, hmemU] at hq; rw [hmemO]; tauto
      simp only [gA, gV]; rw [← ordered4_pos_2A39 n _ hq']; simp only [W4_2A39, ← abs_V2A39, V2A39]
      have heq :
          (q.1.2 ^ 2 - q.1.1 ^ 2) * (q.2.1 ^ 2 - q.1.1 ^ 2) * (q.2.2 ^ 2 - q.1.1 ^ 2) *
          (q.2.1 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.1.2 ^ 2) * (q.2.2 ^ 2 - q.2.1 ^ 2) =
          (q.2.2 ^ 2 - q.2.1 ^ 2) * (q.1.1 ^ 2 - q.2.1 ^ 2) * (q.1.2 ^ 2 - q.2.1 ^ 2) *
          (q.1.1 ^ 2 - q.2.2 ^ 2) * (q.1.2 ^ 2 - q.2.2 ^ 2) * (q.1.2 ^ 2 - q.1.1 ^ 2) := by ring
      rw [heq]; ring
  rw [← Finset.sum_product']
  change ∑ q ∈ U, gA q = 6 * ∑ q ∈ O, gV q
  rw [six_order_split_2A39 n gA htieA, h1, h2, h3, h4, h5, h6]
  ring

private lemma six_order_reduction_2A39 (n : ℤ) :
    (∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
      W4_2A39 n p.1 p.2 r.1 r.2 * V2A39 p.1 p.2 r.1 r.2 =
      2 * ∑ q ∈ ordered4_2A39 n, W4_2A39 n q.1.1 q.1.2 q.2.1 q.2.2 *
        V2A39 q.1.1 q.1.2 q.2.1 q.2.2) ∧
    (∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
      W4_2A39 n p.1 p.2 r.1 r.2 * brentFourfoldWeight p.1 p.2 r.1 r.2 =
      6 * ∑ q ∈ ordered4_2A39 n, W4_2A39 n q.1.1 q.1.2 q.2.1 q.2.2 *
        V2A39 q.1.1 q.1.2 q.2.1 q.2.2) :=
  ⟨six_order_V_2A39 n, six_order_A_2A39 n⟩

private lemma fourfold_eq_Q_combo_2A39 (n : ℤ) :
    (-64) * brentFourfoldSum n =
      24 * (Q2A39 n (q0_2A39 n) (q1_2A39 n) * Q2A39 n (q2_2A39 n) (q3_2A39 n) -
            Q2A39 n (q0_2A39 n) (q2_2A39 n) * Q2A39 n (q1_2A39 n) (q3_2A39 n) +
            Q2A39 n (q0_2A39 n) (q3_2A39 n) * Q2A39 n (q1_2A39 n) (q2_2A39 n)) := by
  have h1 : brentFourfoldSum n =
      4 * ∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
        W4_2A39 n p.1 p.2 r.1 r.2 * brentFourfoldWeight p.1 p.2 r.1 r.2 := by
    unfold brentFourfoldSum
    have hinner : ∀ i j : ℤ,
        ∑ k ∈ Icc (-n) n, ∑ l ∈ Icc (-n) n,
          W4_2A39 n i j k l * brentFourfoldWeight i j k l =
        2 * ∑ r ∈ pairsLT_2A39 n, W4_2A39 n i j r.1 r.2 * brentFourfoldWeight i j r.1 r.2 := by
      intro i j
      apply sum_sq_symm_2A39
      · intro k l
        simp only [W4_2A39, ← abs_V2A39, V2A39]
        have : (j ^ 2 - i ^ 2) * (l ^ 2 - i ^ 2) * (k ^ 2 - i ^ 2) *
            (l ^ 2 - j ^ 2) * (k ^ 2 - j ^ 2) * (k ^ 2 - l ^ 2) =
            -((j ^ 2 - i ^ 2) * (k ^ 2 - i ^ 2) * (l ^ 2 - i ^ 2) *
            (k ^ 2 - j ^ 2) * (l ^ 2 - j ^ 2) * (l ^ 2 - k ^ 2)) := by ring
        rw [this, abs_neg]; ring
      · intro k l hkl
        simp only [brentFourfoldWeight, hkl, sub_self, mul_zero, abs_zero]
    have hrew1 :
        ∑ i ∈ Icc (-n) n, ∑ j ∈ Icc (-n) n, ∑ k ∈ Icc (-n) n, ∑ l ∈ Icc (-n) n,
          brentFourfoldBinomial (2 * n) (n + i) * brentFourfoldBinomial (2 * n) (n + j) *
            brentFourfoldBinomial (2 * n) (n + k) * brentFourfoldBinomial (2 * n) (n + l) *
            brentFourfoldWeight i j k l =
        ∑ i ∈ Icc (-n) n, ∑ j ∈ Icc (-n) n,
          (2 * ∑ r ∈ pairsLT_2A39 n, W4_2A39 n i j r.1 r.2 * brentFourfoldWeight i j r.1 r.2) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact hinner i j
    rw [hrew1]
    have houter := sum_sq_symm_2A39 n
      (fun i j => 2 * ∑ r ∈ pairsLT_2A39 n, W4_2A39 n i j r.1 r.2 * brentFourfoldWeight i j r.1 r.2)
      (by
        intro i j
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [W4_2A39, ← abs_V2A39, V2A39]
        have : (i ^ 2 - j ^ 2) * (r.1 ^ 2 - j ^ 2) * (r.2 ^ 2 - j ^ 2) *
            (r.1 ^ 2 - i ^ 2) * (r.2 ^ 2 - i ^ 2) * (r.2 ^ 2 - r.1 ^ 2) =
            -((j ^ 2 - i ^ 2) * (r.1 ^ 2 - i ^ 2) * (r.2 ^ 2 - i ^ 2) *
            (r.1 ^ 2 - j ^ 2) * (r.2 ^ 2 - j ^ 2) * (r.2 ^ 2 - r.1 ^ 2)) := by ring
        rw [this, abs_neg]; ring)
      (by
        intro i j hij
        rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun r _ => ?_
        simp only [brentFourfoldWeight, hij, sub_self, zero_mul, abs_zero, mul_zero])
    rw [houter, ← Finset.mul_sum]
    ring
  have h2 := six_order_reduction_2A39 n
  have h3 := sum_det4_pairsLT n (q0_2A39 n) (q1_2A39 n) (q2_2A39 n) (q3_2A39 n)
  simp_rw [det4_q_2A39] at h3
  have h4 :
      ∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
        w2A39 n p.1 * w2A39 n p.2 * w2A39 n r.1 * w2A39 n r.2 * ((-64) * V2A39 p.1 p.2 r.1 r.2) =
      (-64) * ∑ p ∈ pairsLT_2A39 n, ∑ r ∈ pairsLT_2A39 n,
        W4_2A39 n p.1 p.2 r.1 r.2 * V2A39 p.1 p.2 r.1 r.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold W4_2A39; ring
  rw [h4] at h3
  linarith

private lemma sum_Ico_sub_2A39 (F : ℤ → ℤ) (a b : ℤ) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (F (i + 1) - F i) = F b - F a := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = a + d := ⟨(b - a).toNat, by omega⟩
  clear hab
  induction d with
  | zero => simp
  | succ k ih =>
    have h1 : Ico a (a + (k + 1 : ℕ)) = insert (a + k) (Ico a (a + k)) := by
      ext x
      simp only [mem_Ico, mem_insert]
      omega
    have hnot : a + (k : ℤ) ∉ Ico a (a + k) := by
      simp only [mem_Ico]; omega
    rw [h1, Finset.sum_insert hnot, ih]
    have h2 : a + ((k + 1 : ℕ) : ℤ) = a + k + 1 := by omega
    rw [h2]
    ring

private lemma Q_telescoping_2A39 (n : ℤ) (hn : 1 ≤ n)
    (F a g : ℤ → ℤ)
    (hF_lo : F (-n) = 0)
    (hF_hi : F (n + 1) = 0)
    (hF_sym : ∀ k, F (1 - k) = -F k)
    (hdiff : ∀ i, F (i + 1) - F i = a i)
    (hg_even : ∀ i, g (-i) = g i) :
    ∑ p ∈ pairsLT_2A39 n, (a p.1 * g p.2 - a p.2 * g p.1) =
      4 * (∑ k ∈ Icc 1 n, g k * (F k + F (k + 1))) + 2 * g 0 * F 1 := by
  rw [Finset.sum_sub_distrib]
  have hpart1 :
      ∑ p ∈ pairsLT_2A39 n, a p.1 * g p.2 =
      4 * ∑ k ∈ Icc 1 n, g k * F k := by
    have hrew :
        ∑ p ∈ pairsLT_2A39 n, a p.1 * g p.2 =
        ∑ j ∈ Icc (-n) n, g j * (∑ i ∈ (Icc (-n) n).filter (fun i => i ^ 2 < j ^ 2), a i) := by
      unfold pairsLT_2A39
      rw [Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hrew]
    have hinner : ∀ k : ℤ, 1 ≤ k → k ≤ n →
        ∑ i ∈ (Icc (-n) n).filter (fun i => i ^ 2 < k ^ 2), a i = 2 * F k := by
      intro k hk1 hkn
      have hset : (Icc (-n) n).filter (fun i => i ^ 2 < k ^ 2) = Ico (1 - k) k := by
        ext i
        simp only [mem_filter, mem_Icc, mem_Ico]
        constructor
        · intro ⟨⟨_, _⟩, hsq⟩
          have h1 : i < k := by nlinarith
          have h2 : -k < i := by nlinarith
          omega
        · intro ⟨h1, h2⟩
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          nlinarith
      rw [hset]
      simp_rw [← hdiff]
      rw [sum_Ico_sub_2A39 F (1 - k) k (by omega), hF_sym k]
      ring
    have hinner_neg : ∀ k : ℤ, 1 ≤ k → k ≤ n →
        ∑ i ∈ (Icc (-n) n).filter (fun i => i ^ 2 < (-k) ^ 2), a i = 2 * F k := by
      intro k hk1 hkn
      have : (-k) ^ 2 = k ^ 2 := by ring
      rw [this]
      exact hinner k hk1 hkn
    have hsplit_j : ∀ (f : ℤ → ℤ),
        ∑ j ∈ Icc (-n) n, f j = f 0 + ∑ k ∈ Icc 1 n, (f k + f (-k)) := by
      intro f
      have hdisj : Disjoint (Icc 1 n) ((Icc 1 n).image (fun k => -k)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_Icc, mem_image] at hx1 hx2
        rcases hx2 with ⟨y, hy, rfl⟩
        omega
      have h0not : (0 : ℤ) ∉ Icc 1 n ∪ (Icc 1 n).image (fun k => -k) := by
        simp only [mem_union, mem_Icc, mem_image]
        rintro (h | ⟨y, hy, hy0⟩) <;> omega
      have hunion : Icc (-n) n = insert 0 (Icc 1 n ∪ (Icc 1 n).image (fun k => -k)) := by
        ext x
        simp only [mem_Icc, mem_insert, mem_union, mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hx0 : x = 0
          · left; exact hx0
          · right
            by_cases hxp : 1 ≤ x
            · left; exact ⟨hxp, h2⟩
            · right; exact ⟨-x, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
      rw [hunion, Finset.sum_insert h0not, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_add_distrib]
    rw [hsplit_j]
    have hzero : (Icc (-n) n).filter (fun i => i ^ 2 < (0 : ℤ) ^ 2) = ∅ := by
      ext i; simp only [mem_filter, notMem_empty, iff_false]; intro h; nlinarith [h.2]
    rw [hzero, Finset.sum_empty, mul_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [mem_Icc] at hk
    rw [hinner k hk.1 hk.2, hinner_neg k hk.1 hk.2, hg_even k]
    ring
  have hpart2 :
      ∑ p ∈ pairsLT_2A39 n, a p.2 * g p.1 =
      -(4 * ∑ k ∈ Icc 1 n, g k * F (k + 1)) - 2 * g 0 * F 1 := by
    have hrew :
        ∑ p ∈ pairsLT_2A39 n, a p.2 * g p.1 =
        ∑ i ∈ Icc (-n) n, g i * (∑ j ∈ (Icc (-n) n).filter (fun j => i ^ 2 < j ^ 2), a j) := by
      unfold pairsLT_2A39
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hrew]
    have houter_k : ∀ k : ℤ, 0 ≤ k → k ≤ n →
        ∑ j ∈ (Icc (-n) n).filter (fun j => k ^ 2 < j ^ 2), a j = -2 * F (k + 1) := by
      intro k hk0 hkn
      have hdisj : Disjoint (Ico (-n) (-k)) (Ico (k + 1) (n + 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_Ico] at hx1 hx2
        omega
      have hset : (Icc (-n) n).filter (fun j => k ^ 2 < j ^ 2) =
          Ico (-n) (-k) ∪ Ico (k + 1) (n + 1) := by
        ext j
        simp only [mem_filter, mem_Icc, mem_union, mem_Ico]
        constructor
        · intro ⟨⟨h1, h2⟩, hsq⟩
          by_cases hj : j < -k
          · left; omega
          · right
            have : k < j := by nlinarith
            omega
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine ⟨⟨by omega, by omega⟩, ?_⟩; nlinarith
          · refine ⟨⟨by omega, by omega⟩, ?_⟩; nlinarith
      rw [hset, Finset.sum_union hdisj]
      simp_rw [← hdiff]
      rw [sum_Ico_sub_2A39 F (-n) (-k) (by omega), sum_Ico_sub_2A39 F (k + 1) (n + 1) (by omega),
          hF_lo, hF_hi]
      have hsym := hF_sym (k + 1)
      have heq : 1 - (k + 1) = -k := by ring
      rw [heq] at hsym
      linarith
    have hsplit_i : ∀ (f : ℤ → ℤ),
        ∑ i ∈ Icc (-n) n, f i = f 0 + ∑ k ∈ Icc 1 n, (f k + f (-k)) := by
      intro f
      have hdisj : Disjoint (Icc 1 n) ((Icc 1 n).image (fun k => -k)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [mem_Icc, mem_image] at hx1 hx2
        rcases hx2 with ⟨y, hy, rfl⟩
        omega
      have h0not : (0 : ℤ) ∉ Icc 1 n ∪ (Icc 1 n).image (fun k => -k) := by
        simp only [mem_union, mem_Icc, mem_image]
        rintro (h | ⟨y, hy, hy0⟩) <;> omega
      have hunion : Icc (-n) n = insert 0 (Icc 1 n ∪ (Icc 1 n).image (fun k => -k)) := by
        ext x
        simp only [mem_Icc, mem_insert, mem_union, mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hx0 : x = 0
          · left; exact hx0
          · right
            by_cases hxp : 1 ≤ x
            · left; exact ⟨hxp, h2⟩
            · right; exact ⟨-x, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
      rw [hunion, Finset.sum_insert h0not, Finset.sum_union hdisj,
          Finset.sum_image (fun a _ b _ h => by omega), ← Finset.sum_add_distrib]
    rw [hsplit_i]
    rw [houter_k 0 (by omega) (by omega), zero_add]
    have hsum :
        ∑ k ∈ Icc 1 n, (g k * ∑ j ∈ (Icc (-n) n).filter (fun j => k ^ 2 < j ^ 2), a j +
          g (-k) * ∑ j ∈ (Icc (-n) n).filter (fun j => (-k) ^ 2 < j ^ 2), a j) =
        -(4 * ∑ k ∈ Icc 1 n, g k * F (k + 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_Icc] at hk
      have hneg : (-k) ^ 2 = k ^ 2 := by ring
      rw [hneg, houter_k k (by omega) hk.2, hg_even k]
      ring
    rw [hsum]
    ring
  rw [hpart1, hpart2]
  have hcomb :
      4 * ∑ k ∈ Icc 1 n, g k * (F k + F (k + 1)) =
      4 * ∑ k ∈ Icc 1 n, g k * F k + 4 * ∑ k ∈ Icc 1 n, g k * F (k + 1) := by
    simp_rw [mul_add, Finset.sum_add_distrib]; ring
  linarith

private def F1_2A39 (n i : ℤ) : ℤ := (2 * i - 1) * (n + i) * w2A39 n i
private def F2_2A39 (n i : ℤ) : ℤ := (2 * i - 1) * (i * (i - 1)) * (n + i) * w2A39 n i
private def F3_2A39 (n i : ℤ) : ℤ := (2 * i - 1) * (i * (i - 1)) ^ 2 * (n + i) * w2A39 n i

private lemma u_sym_2A39 (n k : ℤ) (hn : 0 ≤ n) :
    (n + (1 - k)) * w2A39 n (1 - k) = (n + k) * w2A39 n k := by
  have h1 := w2A39_recurrence n (k - 1) hn
  have h2 : k - 1 + 1 = k := by ring
  have h3 : n + (k - 1) + 1 = n + k := by ring
  have h4 : n - (k - 1) = n + (1 - k) := by ring
  rw [h2, h3, h4] at h1
  have h5 : w2A39 n (1 - k) = w2A39 n (k - 1) := by
    have : 1 - k = -(k - 1) := by ring
    rw [this, w2A39_neg]
  rw [h5]
  exact h1.symm

private lemma F1_props_2A39 (n : ℤ) (hn : 0 ≤ n) :
    F1_2A39 n (-n) = 0 ∧ F1_2A39 n (n + 1) = 0 ∧
    (∀ k, F1_2A39 n (1 - k) = -F1_2A39 n k) ∧
    (∀ i, F1_2A39 n (i + 1) - F1_2A39 n i = q1_2A39 n i * w2A39 n i) ∧
    (∀ k, F1_2A39 n k + F1_2A39 n (k + 1) = (4 * n - 2) * k * w2A39 n k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold F1_2A39; ring
  · unfold F1_2A39; rw [w2A39_eq_zero_of_gt n (n + 1) (by omega)]; ring
  · intro k
    unfold F1_2A39
    have hu := u_sym_2A39 n k hn
    calc (2 * (1 - k) - 1) * (n + (1 - k)) * w2A39 n (1 - k)
        = -(2 * k - 1) * ((n + (1 - k)) * w2A39 n (1 - k)) := by ring
      _ = -(2 * k - 1) * ((n + k) * w2A39 n k) := by rw [hu]
      _ = -((2 * k - 1) * (n + k) * w2A39 n k) := by ring
  · intro i
    unfold F1_2A39 q1_2A39
    have hr := w2A39_recurrence n i hn
    calc (2 * (i + 1) - 1) * (n + (i + 1)) * w2A39 n (i + 1) - (2 * i - 1) * (n + i) * w2A39 n i
        = (2 * i + 1) * ((n + i + 1) * w2A39 n (i + 1)) - (2 * i - 1) * (n + i) * w2A39 n i := by ring
      _ = (2 * i + 1) * ((n - i) * w2A39 n i) - (2 * i - 1) * (n + i) * w2A39 n i := by rw [hr]
      _ = (-4 * i ^ 2 + 2 * n) * w2A39 n i := by ring
  · intro k
    unfold F1_2A39
    have hr := w2A39_recurrence n k hn
    calc (2 * k - 1) * (n + k) * w2A39 n k + (2 * (k + 1) - 1) * (n + (k + 1)) * w2A39 n (k + 1)
        = (2 * k - 1) * (n + k) * w2A39 n k + (2 * k + 1) * ((n + k + 1) * w2A39 n (k + 1)) := by ring
      _ = (2 * k - 1) * (n + k) * w2A39 n k + (2 * k + 1) * ((n - k) * w2A39 n k) := by rw [hr]
      _ = (4 * n - 2) * k * w2A39 n k := by ring

private lemma F2_props_2A39 (n : ℤ) (hn : 0 ≤ n) :
    F2_2A39 n (-n) = 0 ∧ F2_2A39 n (n + 1) = 0 ∧
    (∀ k, F2_2A39 n (1 - k) = -F2_2A39 n k) ∧
    (∀ i, F2_2A39 n (i + 1) - F2_2A39 n i = q2_2A39 n i * w2A39 n i) ∧
    (∀ k, F2_2A39 n k + F2_2A39 n (k + 1) = ((4 * n - 6) * k ^ 3 + 2 * n * k) * w2A39 n k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold F2_2A39; ring
  · unfold F2_2A39; rw [w2A39_eq_zero_of_gt n (n + 1) (by omega)]; ring
  · intro k
    unfold F2_2A39
    have hu := u_sym_2A39 n k hn
    calc (2 * (1 - k) - 1) * ((1 - k) * (1 - k - 1)) * (n + (1 - k)) * w2A39 n (1 - k)
        = -(2 * k - 1) * (k * (k - 1)) * ((n + (1 - k)) * w2A39 n (1 - k)) := by ring
      _ = -(2 * k - 1) * (k * (k - 1)) * ((n + k) * w2A39 n k) := by rw [hu]
      _ = -((2 * k - 1) * (k * (k - 1)) * (n + k) * w2A39 n k) := by ring
  · intro i
    unfold F2_2A39 q2_2A39
    have hr := w2A39_recurrence n i hn
    calc (2 * (i + 1) - 1) * ((i + 1) * (i + 1 - 1)) * (n + (i + 1)) * w2A39 n (i + 1) -
          (2 * i - 1) * (i * (i - 1)) * (n + i) * w2A39 n i
        = (2 * i + 1) * ((i + 1) * i) * ((n + i + 1) * w2A39 n (i + 1)) -
          (2 * i - 1) * (i * (i - 1)) * (n + i) * w2A39 n i := by ring
      _ = (2 * i + 1) * ((i + 1) * i) * ((n - i) * w2A39 n i) -
          (2 * i - 1) * (i * (i - 1)) * (n + i) * w2A39 n i := by rw [hr]
      _ = (-4 * i ^ 4 + (6 * n - 2) * i ^ 2) * w2A39 n i := by ring
  · intro k
    unfold F2_2A39
    have hr := w2A39_recurrence n k hn
    calc (2 * k - 1) * (k * (k - 1)) * (n + k) * w2A39 n k +
          (2 * (k + 1) - 1) * ((k + 1) * (k + 1 - 1)) * (n + (k + 1)) * w2A39 n (k + 1)
        = (2 * k - 1) * (k * (k - 1)) * (n + k) * w2A39 n k +
          (2 * k + 1) * ((k + 1) * k) * ((n + k + 1) * w2A39 n (k + 1)) := by ring
      _ = (2 * k - 1) * (k * (k - 1)) * (n + k) * w2A39 n k +
          (2 * k + 1) * ((k + 1) * k) * ((n - k) * w2A39 n k) := by rw [hr]
      _ = ((4 * n - 6) * k ^ 3 + 2 * n * k) * w2A39 n k := by ring

private lemma F3_props_2A39 (n : ℤ) (hn : 0 ≤ n) :
    F3_2A39 n (-n) = 0 ∧ F3_2A39 n (n + 1) = 0 ∧
    (∀ k, F3_2A39 n (1 - k) = -F3_2A39 n k) ∧
    (∀ i, F3_2A39 n (i + 1) - F3_2A39 n i = q3_2A39 n i * w2A39 n i) ∧
    (∀ k, F3_2A39 n k + F3_2A39 n (k + 1) = ((4 * n - 10) * k ^ 5 + (8 * n - 2) * k ^ 3) * w2A39 n k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold F3_2A39; ring
  · unfold F3_2A39; rw [w2A39_eq_zero_of_gt n (n + 1) (by omega)]; ring
  · intro k
    unfold F3_2A39
    have hu := u_sym_2A39 n k hn
    calc (2 * (1 - k) - 1) * ((1 - k) * (1 - k - 1)) ^ 2 * (n + (1 - k)) * w2A39 n (1 - k)
        = -(2 * k - 1) * (k * (k - 1)) ^ 2 * ((n + (1 - k)) * w2A39 n (1 - k)) := by ring
      _ = -(2 * k - 1) * (k * (k - 1)) ^ 2 * ((n + k) * w2A39 n k) := by rw [hu]
      _ = -((2 * k - 1) * (k * (k - 1)) ^ 2 * (n + k) * w2A39 n k) := by ring
  · intro i
    unfold F3_2A39 q3_2A39
    have hr := w2A39_recurrence n i hn
    calc (2 * (i + 1) - 1) * ((i + 1) * (i + 1 - 1)) ^ 2 * (n + (i + 1)) * w2A39 n (i + 1) -
          (2 * i - 1) * (i * (i - 1)) ^ 2 * (n + i) * w2A39 n i
        = (2 * i + 1) * ((i + 1) * i) ^ 2 * ((n + i + 1) * w2A39 n (i + 1)) -
          (2 * i - 1) * (i * (i - 1)) ^ 2 * (n + i) * w2A39 n i := by ring
      _ = (2 * i + 1) * ((i + 1) * i) ^ 2 * ((n - i) * w2A39 n i) -
          (2 * i - 1) * (i * (i - 1)) ^ 2 * (n + i) * w2A39 n i := by rw [hr]
      _ = (-4 * i ^ 6 + (10 * n - 8) * i ^ 4 + 2 * n * i ^ 2) * w2A39 n i := by ring
  · intro k
    unfold F3_2A39
    have hr := w2A39_recurrence n k hn
    calc (2 * k - 1) * (k * (k - 1)) ^ 2 * (n + k) * w2A39 n k +
          (2 * (k + 1) - 1) * ((k + 1) * (k + 1 - 1)) ^ 2 * (n + (k + 1)) * w2A39 n (k + 1)
        = (2 * k - 1) * (k * (k - 1)) ^ 2 * (n + k) * w2A39 n k +
          (2 * k + 1) * ((k + 1) * k) ^ 2 * ((n + k + 1) * w2A39 n (k + 1)) := by ring
      _ = (2 * k - 1) * (k * (k - 1)) ^ 2 * (n + k) * w2A39 n k +
          (2 * k + 1) * ((k + 1) * k) ^ 2 * ((n - k) * w2A39 n k) := by rw [hr]
      _ = ((4 * n - 10) * k ^ 5 + (8 * n - 2) * k ^ 3) * w2A39 n k := by ring

private def S2A39 (n : ℤ) (p : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, k ^ p * (w2A39 n k) ^ 2

private def H2A39 (n : ℤ) (d : ℕ) (k : ℤ) : ℤ :=
  (k * (k - 1)) ^ d * (n + k) ^ 2 * (w2A39 n k) ^ 2

private lemma H_diff_2A39 (n : ℤ) (hn : 0 ≤ n) (d : ℕ) (k : ℤ) :
    H2A39 n d (k + 1) - H2A39 n d k =
      (((k + 1) * k) ^ d * (n - k) ^ 2 - (k * (k - 1)) ^ d * (n + k) ^ 2) * (w2A39 n k) ^ 2 := by
  unfold H2A39
  have hr := w2A39_recurrence n k hn
  have hr2 : (n + (k + 1)) ^ 2 * (w2A39 n (k + 1)) ^ 2 = (n - k) ^ 2 * (w2A39 n k) ^ 2 := by
    have : ((n + k + 1) * w2A39 n (k + 1)) ^ 2 = ((n - k) * w2A39 n k) ^ 2 := by rw [hr]
    linarith [show ((n + k + 1) * w2A39 n (k + 1)) ^ 2 = (n + (k + 1)) ^ 2 * (w2A39 n (k + 1)) ^ 2 by ring,
              show ((n - k) * w2A39 n k) ^ 2 = (n - k) ^ 2 * (w2A39 n k) ^ 2 by ring]
  calc ((k + 1) * (k + 1 - 1)) ^ d * (n + (k + 1)) ^ 2 * (w2A39 n (k + 1)) ^ 2 -
        (k * (k - 1)) ^ d * (n + k) ^ 2 * (w2A39 n k) ^ 2
      = ((k + 1) * k) ^ d * ((n + (k + 1)) ^ 2 * (w2A39 n (k + 1)) ^ 2) -
        (k * (k - 1)) ^ d * (n + k) ^ 2 * (w2A39 n k) ^ 2 := by ring
    _ = ((k + 1) * k) ^ d * ((n - k) ^ 2 * (w2A39 n k) ^ 2) -
        (k * (k - 1)) ^ d * (n + k) ^ 2 * (w2A39 n k) ^ 2 := by rw [hr2]
    _ = (((k + 1) * k) ^ d * (n - k) ^ 2 - (k * (k - 1)) ^ d * (n + k) ^ 2) * (w2A39 n k) ^ 2 := by ring

private lemma H_sum_2A39 (n : ℤ) (hn : 1 ≤ n) (d : ℕ) :
    ∑ k ∈ Icc 1 n, (((k + 1) * k) ^ d * (n - k) ^ 2 - (k * (k - 1)) ^ d * (n + k) ^ 2) *
      (w2A39 n k) ^ 2 = -H2A39 n d 1 := by
  have hset : Icc (1 : ℤ) n = Ico 1 (n + 1) := by ext x; simp only [mem_Icc, mem_Ico]; omega
  rw [hset]
  simp_rw [← H_diff_2A39 n (by omega) d]
  rw [sum_Ico_sub_2A39 (H2A39 n d) 1 (n + 1) (by omega)]
  have hhi : H2A39 n d (n + 1) = 0 := by
    unfold H2A39; rw [w2A39_eq_zero_of_gt n (n + 1) (by omega)]; ring
  rw [hhi, zero_sub]

private lemma S_closed_forms_2A39 (n : ℤ) (hn : 3 ≤ n) :
    let C := w2A39 n 0
    4 * S2A39 n 1 = n * C ^ 2 ∧
    4 * (2 * n - 1) * S2A39 n 3 = n ^ 3 * C ^ 2 ∧
    4 * (2 * n - 1) * S2A39 n 5 = n ^ 4 * C ^ 2 ∧
    4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 7 = n ^ 4 * (3 * n ^ 2 - 5 * n + 1) * C ^ 2 ∧
    4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 9 = n ^ 4 * (6 * n ^ 3 - 12 * n ^ 2 + 6 * n - 1) * C ^ 2 := by
  intro C
  have hn1 : 1 ≤ n := by omega
  have hH0 : H2A39 n 0 1 = n ^ 2 * C ^ 2 := by
    unfold H2A39
    have hr := w2A39_recurrence n 0 (by omega)
    simp only [add_zero, zero_add, sub_zero] at hr
    have : ((n + 1) * w2A39 n 1) ^ 2 = (n * C) ^ 2 := by rw [hr]
    linarith [show (1 * (1 - 1 : ℤ)) ^ 0 * (n + 1) ^ 2 * (w2A39 n 1) ^ 2 =
                ((n + 1) * w2A39 n 1) ^ 2 by ring,
              show (n * C) ^ 2 = n ^ 2 * C ^ 2 by ring]
  have hHpos : ∀ d, 1 ≤ d → H2A39 n d 1 = 0 := by
    intro d hd
    unfold H2A39
    have : (1 * (1 - 1 : ℤ)) ^ d = 0 := by rw [sub_self, mul_zero, zero_pow (by omega)]
    rw [this]; ring
  have hS1 : 4 * S2A39 n 1 = n * C ^ 2 := by
    have h0 := H_sum_2A39 n hn1 0
    rw [hH0] at h0
    have hrew : ∑ k ∈ Icc 1 n,
        (((k + 1) * k) ^ 0 * (n - k) ^ 2 - (k * (k - 1)) ^ 0 * (n + k) ^ 2) * (w2A39 n k) ^ 2 =
        (-4 * n) * S2A39 n 1 := by
      unfold S2A39
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew] at h0
    have : n * (4 * S2A39 n 1) = n * (n * C ^ 2) := by linarith
    exact mul_left_cancel₀ (by omega : n ≠ 0) this
  have hS3 : 4 * (2 * n - 1) * S2A39 n 3 = n ^ 3 * C ^ 2 := by
    have h1 := H_sum_2A39 n hn1 1
    rw [hHpos 1 (by omega), neg_zero] at h1
    have hrew : ∑ k ∈ Icc 1 n,
        (((k + 1) * k) ^ 1 * (n - k) ^ 2 - (k * (k - 1)) ^ 1 * (n + k) ^ 2) * (w2A39 n k) ^ 2 =
        (-4 * n + 2) * S2A39 n 3 + 2 * n ^ 2 * S2A39 n 1 := by
      unfold S2A39
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew] at h1
    have h2 : 2 * (2 * n - 1) * S2A39 n 3 = 2 * n ^ 2 * S2A39 n 1 := by linarith
    calc 4 * (2 * n - 1) * S2A39 n 3
        = 2 * (2 * (2 * n - 1) * S2A39 n 3) := by ring
      _ = 2 * (2 * n ^ 2 * S2A39 n 1) := by rw [h2]
      _ = n ^ 2 * (4 * S2A39 n 1) := by ring
      _ = n ^ 2 * (n * C ^ 2) := by rw [hS1]
      _ = n ^ 3 * C ^ 2 := by ring
  have hS5 : 4 * (2 * n - 1) * S2A39 n 5 = n ^ 4 * C ^ 2 := by
    have h2 := H_sum_2A39 n hn1 2
    rw [hHpos 2 (by omega), neg_zero] at h2
    have hrew : ∑ k ∈ Icc 1 n,
        (((k + 1) * k) ^ 2 * (n - k) ^ 2 - (k * (k - 1)) ^ 2 * (n + k) ^ 2) * (w2A39 n k) ^ 2 =
        (-4 * n + 4) * S2A39 n 5 + (4 * n ^ 2 - 4 * n) * S2A39 n 3 := by
      unfold S2A39
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew] at h2
    have h3 : (n - 1) * S2A39 n 5 = (n - 1) * (n * S2A39 n 3) := by linarith
    have h4 : S2A39 n 5 = n * S2A39 n 3 := mul_left_cancel₀ (by omega : n - 1 ≠ 0) h3
    calc 4 * (2 * n - 1) * S2A39 n 5
        = n * (4 * (2 * n - 1) * S2A39 n 3) := by rw [h4]; ring
      _ = n * (n ^ 3 * C ^ 2) := by rw [hS3]
      _ = n ^ 4 * C ^ 2 := by ring
  have hS7 : 4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 7 = n ^ 4 * (3 * n ^ 2 - 5 * n + 1) * C ^ 2 := by
    have h3 := H_sum_2A39 n hn1 3
    rw [hHpos 3 (by omega), neg_zero] at h3
    have hrew : ∑ k ∈ Icc 1 n,
        (((k + 1) * k) ^ 3 * (n - k) ^ 2 - (k * (k - 1)) ^ 3 * (n + k) ^ 2) * (w2A39 n k) ^ 2 =
        (-4 * n + 6) * S2A39 n 7 + (6 * n ^ 2 - 12 * n + 2) * S2A39 n 5 + 2 * n ^ 2 * S2A39 n 3 := by
      unfold S2A39
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew] at h3
    have h4 : 2 * (2 * n - 3) * S2A39 n 7 = (6 * n ^ 2 - 12 * n + 2) * S2A39 n 5 + 2 * n ^ 2 * S2A39 n 3 := by
      linarith
    calc 4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 7
        = 2 * (2 * n - 1) * (2 * (2 * n - 3) * S2A39 n 7) := by ring
      _ = 2 * (2 * n - 1) * ((6 * n ^ 2 - 12 * n + 2) * S2A39 n 5 + 2 * n ^ 2 * S2A39 n 3) := by rw [h4]
      _ = (3 * n ^ 2 - 6 * n + 1) * (4 * (2 * n - 1) * S2A39 n 5) + n ^ 2 * (4 * (2 * n - 1) * S2A39 n 3) := by ring
      _ = (3 * n ^ 2 - 6 * n + 1) * (n ^ 4 * C ^ 2) + n ^ 2 * (n ^ 3 * C ^ 2) := by rw [hS5, hS3]
      _ = n ^ 4 * (3 * n ^ 2 - 5 * n + 1) * C ^ 2 := by ring
  have hS9 : 4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 9 =
      n ^ 4 * (6 * n ^ 3 - 12 * n ^ 2 + 6 * n - 1) * C ^ 2 := by
    have h4 := H_sum_2A39 n hn1 4
    rw [hHpos 4 (by omega), neg_zero] at h4
    have hrew : ∑ k ∈ Icc 1 n,
        (((k + 1) * k) ^ 4 * (n - k) ^ 2 - (k * (k - 1)) ^ 4 * (n + k) ^ 2) * (w2A39 n k) ^ 2 =
        (-4 * n + 8) * S2A39 n 9 + (8 * n ^ 2 - 24 * n + 8) * S2A39 n 7 +
          (8 * n ^ 2 - 4 * n) * S2A39 n 5 := by
      unfold S2A39
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hrew] at h4
    have h5 : 4 * (n - 2) * S2A39 n 9 =
        (8 * n ^ 2 - 24 * n + 8) * S2A39 n 7 + (8 * n ^ 2 - 4 * n) * S2A39 n 5 := by linarith
    have h6 : (n - 2) * (4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 9) =
        (n - 2) * (n ^ 4 * (6 * n ^ 3 - 12 * n ^ 2 + 6 * n - 1) * C ^ 2) := by
      calc (n - 2) * (4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 9)
          = (2 * n - 1) * (2 * n - 3) * (4 * (n - 2) * S2A39 n 9) := by ring
        _ = (2 * n - 1) * (2 * n - 3) *
              ((8 * n ^ 2 - 24 * n + 8) * S2A39 n 7 + (8 * n ^ 2 - 4 * n) * S2A39 n 5) := by rw [h5]
        _ = (2 * n ^ 2 - 6 * n + 2) * (4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 7) +
            (2 * n ^ 2 - n) * (2 * n - 3) * (4 * (2 * n - 1) * S2A39 n 5) := by ring
        _ = (2 * n ^ 2 - 6 * n + 2) * (n ^ 4 * (3 * n ^ 2 - 5 * n + 1) * C ^ 2) +
            (2 * n ^ 2 - n) * (2 * n - 3) * (n ^ 4 * C ^ 2) := by rw [hS7, hS5]
        _ = (n - 2) * (n ^ 4 * (6 * n ^ 3 - 12 * n ^ 2 + 6 * n - 1) * C ^ 2) := by ring
    exact mul_left_cancel₀ (by omega : n - 2 ≠ 0) h6
  exact ⟨hS1, hS3, hS5, hS7, hS9⟩

private lemma Q_in_terms_of_S_2A39 (n : ℤ) (hn : 1 ≤ n) :
    let C := w2A39 n 0
    Q2A39 n (q0_2A39 n) (q1_2A39 n) = -(4 * (4 * n - 2) * S2A39 n 1 + 2 * n * C ^ 2) ∧
    Q2A39 n (q0_2A39 n) (q2_2A39 n) = -(4 * (4 * n - 6) * S2A39 n 3 + 8 * n * S2A39 n 1) ∧
    Q2A39 n (q0_2A39 n) (q3_2A39 n) = -(4 * (4 * n - 10) * S2A39 n 5 + 4 * (8 * n - 2) * S2A39 n 3) ∧
    Q2A39 n (q1_2A39 n) (q2_2A39 n) = 4 * (4 * n - 2) * (-4 * S2A39 n 5 + (6 * n - 2) * S2A39 n 3) ∧
    Q2A39 n (q1_2A39 n) (q3_2A39 n) =
      4 * (4 * n - 2) * (-4 * S2A39 n 7 + (10 * n - 8) * S2A39 n 5 + 2 * n * S2A39 n 3) ∧
    Q2A39 n (q2_2A39 n) (q3_2A39 n) =
      4 * ((-4 * (4 * n - 6)) * S2A39 n 9 +
           ((10 * n - 8) * (4 * n - 6) - 8 * n) * S2A39 n 7 +
           (2 * n * (4 * n - 6) + (10 * n - 8) * 2 * n) * S2A39 n 5 +
           (4 * n ^ 2) * S2A39 n 3) := by
  intro C
  have hn0 : 0 ≤ n := by omega
  rcases F1_props_2A39 n hn0 with ⟨h1lo, h1hi, h1sym, h1diff, h1sum⟩
  rcases F2_props_2A39 n hn0 with ⟨h2lo, h2hi, h2sym, h2diff, h2sum⟩
  rcases F3_props_2A39 n hn0 with ⟨h3lo, h3hi, h3sym, h3diff, h3sum⟩
  have hF1_1 : F1_2A39 n 1 = n * C := by
    unfold F1_2A39
    have hr := w2A39_recurrence n 0 hn0
    simp only [add_zero, zero_add, sub_zero] at hr
    linarith
  have hF2_1 : F2_2A39 n 1 = 0 := by unfold F2_2A39; ring
  have hF3_1 : F3_2A39 n 1 = 0 := by unfold F3_2A39; ring
  have hQ_neg : ∀ f g, Q2A39 n f g = -Q2A39 n g f := by
    intro f g
    unfold Q2A39 minor2_2A39
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hQ_rew : ∀ f g, Q2A39 n f g =
      ∑ p ∈ pairsLT_2A39 n, ((f p.1 * w2A39 n p.1) * (g p.2 * w2A39 n p.2) -
        (f p.2 * w2A39 n p.2) * (g p.1 * w2A39 n p.1)) := by
    intro f g
    unfold Q2A39 minor2_2A39
    refine Finset.sum_congr rfl fun p _ => by ring
  have h0_even : ∀ i, q0_2A39 n (-i) * w2A39 n (-i) = q0_2A39 n i * w2A39 n i := by
    intro i; unfold q0_2A39; rw [w2A39_neg]
  have h2_even : ∀ i, q2_2A39 n (-i) * w2A39 n (-i) = q2_2A39 n i * w2A39 n i := by
    intro i; unfold q2_2A39; rw [w2A39_neg]; ring
  have h3_even : ∀ i, q3_2A39 n (-i) * w2A39 n (-i) = q3_2A39 n i * w2A39 n i := by
    intro i; unfold q3_2A39; rw [w2A39_neg]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hQ_neg, hQ_rew]
    rw [Q_telescoping_2A39 n hn (F1_2A39 n) (fun i => q1_2A39 n i * w2A39 n i)
      (fun i => q0_2A39 n i * w2A39 n i) h1lo h1hi h1sym h1diff h0_even]
    simp_rw [h1sum, q0_2A39, hF1_1]
    unfold S2A39
    simp_rw [Finset.mul_sum]
    congr 1
    have hsum : ∑ k ∈ Icc 1 n, (4 * (1 * w2A39 n k * ((4 * n - 2) * k * w2A39 n k))) =
        ∑ k ∈ Icc 1 n, 4 * (4 * n - 2) * (k ^ 1 * (w2A39 n k) ^ 2) := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; ring
  · rw [hQ_neg, hQ_rew]
    rw [Q_telescoping_2A39 n hn (F2_2A39 n) (fun i => q2_2A39 n i * w2A39 n i)
      (fun i => q0_2A39 n i * w2A39 n i) h2lo h2hi h2sym h2diff h0_even]
    simp_rw [h2sum, q0_2A39, hF2_1]
    unfold S2A39
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    have hsum : ∑ k ∈ Icc 1 n, (4 * (1 * w2A39 n k * (((4 * n - 6) * k ^ 3 + 2 * n * k) * w2A39 n k))) =
        ∑ k ∈ Icc 1 n, (4 * (4 * n - 6) * (k ^ 3 * (w2A39 n k) ^ 2) + 8 * n * (k ^ 1 * (w2A39 n k) ^ 2)) := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; ring
  · rw [hQ_neg, hQ_rew]
    rw [Q_telescoping_2A39 n hn (F3_2A39 n) (fun i => q3_2A39 n i * w2A39 n i)
      (fun i => q0_2A39 n i * w2A39 n i) h3lo h3hi h3sym h3diff h0_even]
    simp_rw [h3sum, q0_2A39, hF3_1]
    unfold S2A39
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    have hsum : ∑ k ∈ Icc 1 n, (4 * (1 * w2A39 n k * (((4 * n - 10) * k ^ 5 + (8 * n - 2) * k ^ 3) * w2A39 n k))) =
        ∑ k ∈ Icc 1 n, (4 * (4 * n - 10) * (k ^ 5 * (w2A39 n k) ^ 2) + 4 * (8 * n - 2) * (k ^ 3 * (w2A39 n k) ^ 2)) := by
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum]; ring
  · rw [hQ_rew]
    rw [Q_telescoping_2A39 n hn (F1_2A39 n) (fun i => q1_2A39 n i * w2A39 n i)
      (fun i => q2_2A39 n i * w2A39 n i) h1lo h1hi h1sym h1diff h2_even]
    simp_rw [h1sum, q2_2A39]
    have hq20 : (-4 * (0 : ℤ) ^ 4 + (6 * n - 2) * 0 ^ 2) * w2A39 n 0 = 0 := by ring
    rw [hq20, mul_zero, zero_mul, add_zero]
    unfold S2A39
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · rw [hQ_rew]
    rw [Q_telescoping_2A39 n hn (F1_2A39 n) (fun i => q1_2A39 n i * w2A39 n i)
      (fun i => q3_2A39 n i * w2A39 n i) h1lo h1hi h1sym h1diff h3_even]
    simp_rw [h1sum, q3_2A39]
    have hq30 : (-4 * (0 : ℤ) ^ 6 + (10 * n - 8) * 0 ^ 4 + 2 * n * 0 ^ 2) * w2A39 n 0 = 0 := by ring
    rw [hq30, mul_zero, zero_mul, add_zero]
    unfold S2A39
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  · rw [hQ_rew]
    rw [Q_telescoping_2A39 n hn (F2_2A39 n) (fun i => q2_2A39 n i * w2A39 n i)
      (fun i => q3_2A39 n i * w2A39 n i) h2lo h2hi h2sym h2diff h3_even]
    simp_rw [h2sum, q3_2A39, hF2_1]
    rw [mul_zero, add_zero]
    unfold S2A39
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  by_cases hle2 : n ≤ 2
  · rw [sum_eq_zero_of_le_two n hn hle2]
    have h12 : n = 1 ∨ n = 2 := by omega
    rcases h12 with rfl | rfl
    · ring
    · unfold brentFourfoldBinomial
      rw [ite_eq_right (by omega)]
      ring
  · have hn3 : 3 ≤ n := by omega
    set C := w2A39 n 0
    have hCeq : brentFourfoldBinomial (2 * n) n = C := by
      unfold C w2A39; rw [add_zero]
    rw [hCeq]
    rcases S_closed_forms_2A39 n hn3 with ⟨hS1, hS3, hS5, hS7, hS9⟩
    rcases Q_in_terms_of_S_2A39 n (by omega) with ⟨hQ01, hQ02, hQ03, hQ12, hQ13, hQ23⟩
    set D := 4 * (2 * n - 1) * (2 * n - 3)
    have hD_ne : D ≠ 0 := by
      have : 2 * n - 1 ≠ 0 := by omega
      have : 2 * n - 3 ≠ 0 := by omega
      positivity
    have hQ01_D : D * Q2A39 n (q0_2A39 n) (q1_2A39 n) =
        -(4 * (2 * n - 1) * (2 * n - 3) * (4 * n ^ 2) * C ^ 2) := by
      rw [hQ01]
      calc D * -(4 * (4 * n - 2) * S2A39 n 1 + 2 * n * C ^ 2)
          = -((2 * n - 1) * (2 * n - 3) * (4 * (4 * n - 2) * (4 * S2A39 n 1) + 8 * n * C ^ 2)) := by
            unfold D; ring
        _ = -((2 * n - 1) * (2 * n - 3) * (4 * (4 * n - 2) * (n * C ^ 2) + 8 * n * C ^ 2)) := by
            rw [hS1]
        _ = -(4 * (2 * n - 1) * (2 * n - 3) * (4 * n ^ 2) * C ^ 2) := by ring
    have hQ02_D : D * Q2A39 n (q0_2A39 n) (q2_2A39 n) =
        -(4 * (2 * n - 3) * ((4 * n - 6) * n ^ 3 + 2 * n ^ 2 * (2 * n - 1)) * C ^ 2) := by
      rw [hQ02]
      calc D * -(4 * (4 * n - 6) * S2A39 n 3 + 8 * n * S2A39 n 1)
          = -((2 * n - 3) * (4 * (4 * n - 6) * (4 * (2 * n - 1) * S2A39 n 3) +
              8 * n * (2 * n - 1) * (4 * S2A39 n 1))) := by unfold D; ring
        _ = -((2 * n - 3) * (4 * (4 * n - 6) * (n ^ 3 * C ^ 2) +
              8 * n * (2 * n - 1) * (n * C ^ 2))) := by rw [hS3, hS1]
        _ = -(4 * (2 * n - 3) * ((4 * n - 6) * n ^ 3 + 2 * n ^ 2 * (2 * n - 1)) * C ^ 2) := by ring
    have hQ03_D : D * Q2A39 n (q0_2A39 n) (q3_2A39 n) =
        -(4 * (2 * n - 3) * ((4 * n - 10) * n ^ 4 + (8 * n - 2) * n ^ 3) * C ^ 2) := by
      rw [hQ03]
      calc D * -(4 * (4 * n - 10) * S2A39 n 5 + 4 * (8 * n - 2) * S2A39 n 3)
          = -((2 * n - 3) * (4 * (4 * n - 10) * (4 * (2 * n - 1) * S2A39 n 5) +
              4 * (8 * n - 2) * (4 * (2 * n - 1) * S2A39 n 3))) := by unfold D; ring
        _ = -((2 * n - 3) * (4 * (4 * n - 10) * (n ^ 4 * C ^ 2) +
              4 * (8 * n - 2) * (n ^ 3 * C ^ 2))) := by rw [hS5, hS3]
        _ = -(4 * (2 * n - 3) * ((4 * n - 10) * n ^ 4 + (8 * n - 2) * n ^ 3) * C ^ 2) := by ring
    have hQ12_D : D * Q2A39 n (q1_2A39 n) (q2_2A39 n) =
        4 * (4 * n - 2) * (2 * n - 3) * (-4 * n ^ 4 + (6 * n - 2) * n ^ 3) * C ^ 2 := by
      rw [hQ12]
      calc D * (4 * (4 * n - 2) * (-4 * S2A39 n 5 + (6 * n - 2) * S2A39 n 3))
          = 4 * (4 * n - 2) * (2 * n - 3) *
              (-4 * (4 * (2 * n - 1) * S2A39 n 5) + (6 * n - 2) * (4 * (2 * n - 1) * S2A39 n 3)) := by
            unfold D; ring
        _ = 4 * (4 * n - 2) * (2 * n - 3) *
              (-4 * (n ^ 4 * C ^ 2) + (6 * n - 2) * (n ^ 3 * C ^ 2)) := by rw [hS5, hS3]
        _ = 4 * (4 * n - 2) * (2 * n - 3) * (-4 * n ^ 4 + (6 * n - 2) * n ^ 3) * C ^ 2 := by ring
    have hQ13_D : D * Q2A39 n (q1_2A39 n) (q3_2A39 n) =
        4 * (4 * n - 2) * (-4 * n ^ 4 * (3 * n ^ 2 - 5 * n + 1) +
          (10 * n - 8) * (2 * n - 3) * n ^ 4 + 2 * n * (2 * n - 3) * n ^ 3) * C ^ 2 := by
      rw [hQ13]
      calc D * (4 * (4 * n - 2) * (-4 * S2A39 n 7 + (10 * n - 8) * S2A39 n 5 + 2 * n * S2A39 n 3))
          = 4 * (4 * n - 2) * (-4 * (4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 7) +
              (10 * n - 8) * (2 * n - 3) * (4 * (2 * n - 1) * S2A39 n 5) +
              2 * n * (2 * n - 3) * (4 * (2 * n - 1) * S2A39 n 3)) := by unfold D; ring
        _ = 4 * (4 * n - 2) * (-4 * (n ^ 4 * (3 * n ^ 2 - 5 * n + 1) * C ^ 2) +
              (10 * n - 8) * (2 * n - 3) * (n ^ 4 * C ^ 2) +
              2 * n * (2 * n - 3) * (n ^ 3 * C ^ 2)) := by rw [hS7, hS5, hS3]
        _ = 4 * (4 * n - 2) * (-4 * n ^ 4 * (3 * n ^ 2 - 5 * n + 1) +
              (10 * n - 8) * (2 * n - 3) * n ^ 4 + 2 * n * (2 * n - 3) * n ^ 3) * C ^ 2 := by ring
    have hQ23_D : D * Q2A39 n (q2_2A39 n) (q3_2A39 n) =
        4 * ((-4 * (4 * n - 6)) * (n ^ 4 * (6 * n ^ 3 - 12 * n ^ 2 + 6 * n - 1)) +
             ((10 * n - 8) * (4 * n - 6) - 8 * n) * (n ^ 4 * (3 * n ^ 2 - 5 * n + 1)) +
             (2 * n * (4 * n - 6) + (10 * n - 8) * 2 * n) * (2 * n - 3) * n ^ 4 +
             (4 * n ^ 2) * (2 * n - 3) * n ^ 3) * C ^ 2 := by
      rw [hQ23]
      calc D * (4 * ((-4 * (4 * n - 6)) * S2A39 n 9 +
               ((10 * n - 8) * (4 * n - 6) - 8 * n) * S2A39 n 7 +
               (2 * n * (4 * n - 6) + (10 * n - 8) * 2 * n) * S2A39 n 5 +
               (4 * n ^ 2) * S2A39 n 3))
          = 4 * ((-4 * (4 * n - 6)) * (4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 9) +
                 ((10 * n - 8) * (4 * n - 6) - 8 * n) * (4 * (2 * n - 1) * (2 * n - 3) * S2A39 n 7) +
                 (2 * n * (4 * n - 6) + (10 * n - 8) * 2 * n) * (2 * n - 3) * (4 * (2 * n - 1) * S2A39 n 5) +
                 (4 * n ^ 2) * (2 * n - 3) * (4 * (2 * n - 1) * S2A39 n 3)) := by unfold D; ring
        _ = 4 * ((-4 * (4 * n - 6)) * (n ^ 4 * (6 * n ^ 3 - 12 * n ^ 2 + 6 * n - 1) * C ^ 2) +
                 ((10 * n - 8) * (4 * n - 6) - 8 * n) * (n ^ 4 * (3 * n ^ 2 - 5 * n + 1) * C ^ 2) +
                 (2 * n * (4 * n - 6) + (10 * n - 8) * 2 * n) * (2 * n - 3) * (n ^ 4 * C ^ 2) +
                 (4 * n ^ 2) * (2 * n - 3) * (n ^ 3 * C ^ 2)) := by rw [hS9, hS7, hS5, hS3]
        _ = 4 * ((-4 * (4 * n - 6)) * (n ^ 4 * (6 * n ^ 3 - 12 * n ^ 2 + 6 * n - 1)) +
                 ((10 * n - 8) * (4 * n - 6) - 8 * n) * (n ^ 4 * (3 * n ^ 2 - 5 * n + 1)) +
                 (2 * n * (4 * n - 6) + (10 * n - 8) * 2 * n) * (2 * n - 3) * n ^ 4 +
                 (4 * n ^ 2) * (2 * n - 3) * n ^ 3) * C ^ 2 := by ring
    have hbin : D * brentFourfoldBinomial (2 * n - 4) (n - 1) = n * (n - 2) * C := by
      have hbr := binom_ratio_2A39 n hn3
      rw [hCeq] at hbr
      exact hbr
    have hmain := fourfold_eq_Q_combo_2A39 n
    have hscaled :
        ((-64) * D ^ 2) * brentFourfoldSum n =
        ((-64) * D ^ 2) * (96 * n ^ 5 * (n - 1) ^ 3 * brentFourfoldBinomial (2 * n - 4) (n - 1) * C ^ 3) := by
      calc ((-64) * D ^ 2) * brentFourfoldSum n
          = D ^ 2 * ((-64) * brentFourfoldSum n) := by ring
        _ = D ^ 2 * (24 * (Q2A39 n (q0_2A39 n) (q1_2A39 n) * Q2A39 n (q2_2A39 n) (q3_2A39 n) -
              Q2A39 n (q0_2A39 n) (q2_2A39 n) * Q2A39 n (q1_2A39 n) (q3_2A39 n) +
              Q2A39 n (q0_2A39 n) (q3_2A39 n) * Q2A39 n (q1_2A39 n) (q2_2A39 n))) := by rw [hmain]
        _ = 24 * ((D * Q2A39 n (q0_2A39 n) (q1_2A39 n)) * (D * Q2A39 n (q2_2A39 n) (q3_2A39 n)) -
              (D * Q2A39 n (q0_2A39 n) (q2_2A39 n)) * (D * Q2A39 n (q1_2A39 n) (q3_2A39 n)) +
              (D * Q2A39 n (q0_2A39 n) (q3_2A39 n)) * (D * Q2A39 n (q1_2A39 n) (q2_2A39 n))) := by ring
        _ = (-64) * D * (96 * n ^ 5 * (n - 1) ^ 3 * (n * (n - 2) * C) * C ^ 3) := by
            rw [hQ01_D, hQ02_D, hQ03_D, hQ12_D, hQ13_D, hQ23_D]
            unfold D
            ring
        _ = (-64) * D * (96 * n ^ 5 * (n - 1) ^ 3 * (D * brentFourfoldBinomial (2 * n - 4) (n - 1)) * C ^ 3) := by
            rw [← hbin]
        _ = ((-64) * D ^ 2) * (96 * n ^ 5 * (n - 1) ^ 3 * brentFourfoldBinomial (2 * n - 4) (n - 1) * C ^ 3) := by
            ring
    have hcoeff_ne : (-64 : ℤ) * D ^ 2 ≠ 0 := by
      have : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
      exact mul_ne_zero (by norm_num) this
    exact mul_left_cancel₀ hcoeff_ne hscaled
