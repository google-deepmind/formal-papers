module

public import PaperLib.GroupTheory.LatticeNormalReflection.NormalLattice
public import PaperLib.GroupTheory.LatticeNormalReflection.Quasihamiltonian
public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Positivity

/-!
# Normality, Subgroup Permutability, and Subgroup Commutativity Degree of Finite Dihedral Groups

For finite dihedral groups `DihedralGroup n` ($0 < n$, order $2n$), this module develops the exact
normality criterion, binary subgroup permutability criterion, fiberwise permutable-partner counts,
and subgroup commutativity degree formulas, building directly on `DihedralGroup.dihedralSubgroup`,
`DihedralGroup.nonRotationSubgroupEquiv`, `DihedralGroup.card_subgroups`,
`Subgroup.ArePermutable`, `Group.permutableSubgroupSet`, `Group.subgroupCommutativityDegree`, and
`Subgroup.normalSublattice`:

1. **Normality of subgroups**: Every rotation subgroup $H \le \mathrm{TauCeti.dihedralRotations}\ n$
   is normal in `DihedralGroup n` (for all $n \in \mathbb{N}$). For $0 < n$ and $d \mid n$, a
   non-rotation subgroup `dihedralSubgroup n d j` is normal if and only if $(n / d) \mid 2$.
   Consequently, $|\mathcal{N}(D_n)| = \sigma_0(n) + 1$ for odd $n$, $|\mathcal{N}(D_n)| =
   \sigma_0(n) + 3$ for positive even $n$, and $|\mathcal{N}(D_{2^k})| = k + 4$ for $1 \le k$.
2. **Binary subgroup permutability**: For $0 < n$, divisors $r, s \mid n$, and $i, j \in
   \mathbb{Z}/n\mathbb{Z}$, the dihedral subgroups `dihedralSubgroup n r i` and
   `dihedralSubgroup n s j` permute if and only if
   $2(i - j) \equiv 0 \pmod{n / \mathrm{lcm}(r, s)}$.
3. **Permutable-partner counts**: Every rotation subgroup permutes with all $\sigma_1(n) +
   \sigma_0(n)$ subgroups of $D_n$, whereas for $0 < n$ and $r \mid n$,
   $$|\mathcal{C}(\mathrm{dihedralSubgroup}\ n\ r\ i)| = \sigma_0(n) +
     \sum_{s \mid n} \frac{\mathrm{lcm}(r, s)}{s}
       \gcd\!\left(2, \frac{n}{\mathrm{lcm}(r, s)}\right),$$
   independent of $i$. We derive closed forms for $r = 1$ and $r = p$ ($p$ prime) in both odd and
   $2^m n'$ ($n'$ odd) moduli, as well as for $n = 2^k$ and $r = 2^j$ ($j \le k$).
4. **Subgroup commutativity degree**: Summing fiberwise gives the exact permutable-pair count for
   every `DihedralGroup n` ($0 < n$), the closed rational formula for `DihedralGroup (2 ^ k)`
   (all $k \in \mathbb{N}$), and concrete evaluations $sd(D_3) = 5/6$, $sd(D_4) = 23/25$, and
   $sd(D_6) = 101/128$.

## Main declarations

* **Normality**: `DihedralGroup.normal_of_le_rotations`,
  `DihedralGroup.normal_dihedralSubgroup_iff`, `DihedralGroup.card_normalSublattice_of_odd`,
  `DihedralGroup.card_normalSublattice_of_even`, `DihedralGroup.card_normalSublattice_two_pow`.
* **Binary permutability**: `DihedralGroup.arePermutable_dihedralSubgroup_iff`.
* **Permutable-partner counts**: `DihedralGroup.natCard_permutableSubgroupSet_of_le_rotations`,
  `DihedralGroup.natCard_permutableSubgroupSet_dihedralSubgroup`,
  `DihedralGroup.natCard_permutableSubgroupSet_one_of_odd`,
  `DihedralGroup.natCard_permutableSubgroupSet_one_of_two_pow_mul_odd`,
  `DihedralGroup.natCard_permutableSubgroupSet_prime_of_odd`,
  `DihedralGroup.natCard_permutableSubgroupSet_prime_of_two_pow_mul_odd`,
  `DihedralGroup.natCard_permutableSubgroupSet_two_pow_of_lt`,
  `DihedralGroup.natCard_permutableSubgroupSet_two_pow`.
* **Subgroup commutativity degree**: `DihedralGroup.natCard_permutablePairs`,
  `DihedralGroup.subgroupCommutativityDegree_two_pow`,
  `DihedralGroup.subgroupCommutativityDegree_three`,
  `DihedralGroup.subgroupCommutativityDegree_four`,
  `DihedralGroup.subgroupCommutativityDegree_six`.
-/

public section

open scoped Pointwise

namespace DihedralGroup

/-! ### 1. Private Arithmetic and Subgroup-Splitting Helpers -/

section PrivateHelpers

private lemma natCard_subgroups_split {n : ℕ} (hn : 0 < n)
    (P : Subgroup (DihedralGroup n) → Prop)
    (hRot : ∀ H ≤ TauCeti.dihedralRotations n, P H) :
    Nat.card {H : Subgroup (DihedralGroup n) // P H} =
      ArithmeticFunction.sigma 0 n +
        ∑ d ∈ n.divisors,
          Nat.card {j₀ : ZMod (n / d) // P (dihedralSubgroup n d (j₀.val : ZMod n))} := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hfinSub : Finite (Subgroup (DihedralGroup n)) :=
    Finite.of_injective (fun H : Subgroup (DihedralGroup n) ↦ (H : Set (DihedralGroup n)))
      SetLike.coe_injective
  let R := TauCeti.dihedralRotations n
  let e1 : {H : Subgroup (DihedralGroup n) // P H} ≃
      {H : Subgroup (DihedralGroup n) // H ≤ R} ⊕
        {H : {K : Subgroup (DihedralGroup n) // ¬ K ≤ R} // P H.val} :=
    { toFun := fun ⟨H, hP⟩ ↦
        if hR : H ≤ R then Sum.inl ⟨H, hR⟩ else Sum.inr ⟨⟨H, hR⟩, hP⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨H, hR⟩ => ⟨H, hRot H hR⟩
        | Sum.inr ⟨⟨H, _⟩, hP⟩ => ⟨H, hP⟩
      left_inv := fun ⟨H, hP⟩ ↦ by
        by_cases hR : H ≤ R
        · simp [hR]
        · simp [hR]
      right_inv := fun s ↦ by
        rcases s with ⟨H, hR⟩ | ⟨⟨H, hR⟩, hP⟩
        · simp [hR]
        · simp [hR] }
  let eNR := nonRotationSubgroupEquiv hn
  let e2 : {H : {K : Subgroup (DihedralGroup n) // ¬ K ≤ R} // P H.val} ≃
      Σ d : n.divisors, {j₀ : ZMod (n / d.val) // P (dihedralSubgroup n d.val (j₀.val : ZMod n))} :=
    { toFun := fun ⟨H, hP⟩ ↦
        ⟨(eNR H).1, ⟨(eNR H).2, by
          have heq : (eNR.symm (eNR H) : Subgroup (DihedralGroup n)) = H.val :=
            congrArg Subtype.val (eNR.left_inv H)
          rw [nonRotationSubgroupEquiv_symm_apply] at heq
          rwa [heq]⟩⟩
      invFun := fun ⟨d, ⟨j₀, hP⟩⟩ ↦ ⟨eNR.symm ⟨d, j₀⟩, hP⟩
      left_inv := fun ⟨H, _⟩ ↦ Subtype.ext (eNR.left_inv H)
      right_inv := fun ⟨d, ⟨j₀, hP⟩⟩ ↦ by
        dsimp only
        have h : eNR (eNR.symm ⟨d, j₀⟩) = ⟨d, j₀⟩ := eNR.right_inv ⟨d, j₀⟩
        have hsub : ∀ {p₁ p₂ : (d : n.divisors) × ZMod (n / d.val)}
            {q₁ : P (dihedralSubgroup n p₁.1.val (p₁.2.val : ZMod n))}
            {q₂ : P (dihedralSubgroup n p₂.1.val (p₂.2.val : ZMod n))},
            p₁ = p₂ →
            (⟨p₁.1, ⟨p₁.2, q₁⟩⟩ :
                Σ d : n.divisors,
                  {x : ZMod (n / d.val) // P (dihedralSubgroup n d.val (x.val : ZMod n))}) =
              ⟨p₂.1, ⟨p₂.2, q₂⟩⟩ := by
          rintro ⟨d₁, a₁⟩ _ _ _ rfl
          rfl
        exact hsub h }
  have hfinFib : ∀ d : n.divisors,
      Finite {j₀ : ZMod (n / d.val) // P (dihedralSubgroup n d.val (j₀.val : ZMod n))} := fun d ↦ by
    have hd : d.val ∣ n := (Nat.mem_divisors.mp d.property).1
    have hpos : 0 < n / d.val := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    have : NeZero (n / d.val) := ⟨hpos.ne'⟩
    infer_instance
  rw [Nat.card_congr e1, Nat.card_sum, Nat.card_congr e2, Nat.card_sigma,
    Finset.sum_coe_sort n.divisors
      (fun d ↦ Nat.card {j₀ : ZMod (n / d) // P (dihedralSubgroup n d (j₀.val : ZMod n))})]
  congr 1
  exact natCard_rotationSubgroups hn

private lemma gcd_div_eq_div_lcm {n r s : ℕ} (hn : 0 < n) (hr : r ∣ n) (hs : s ∣ n) :
    Nat.gcd (n / r) (n / s) = n / Nat.lcm r s := by
  have hm_dvd : Nat.lcm r s ∣ n := Nat.lcm_dvd hr hs
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr hn
  have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs hn
  have hm_pos : 0 < Nat.lcm r s := Nat.pos_of_dvd_of_pos hm_dvd hn
  refine Nat.dvd_antisymm ?_ ?_
  · set d := Nat.gcd (n / r) (n / s)
    have hd_a : d ∣ n / r := Nat.gcd_dvd_left _ _
    have hd_b : d ∣ n / s := Nat.gcd_dvd_right _ _
    have hd_n : d ∣ n := dvd_trans hd_a (Nat.div_dvd_of_dvd hr)
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_n hn
    have hr_nd : r ∣ n / d := by
      have h1 : r * d ∣ r * (n / r) := mul_dvd_mul_left r hd_a
      rw [Nat.mul_div_cancel' hr] at h1
      have h2 : r * d ∣ (n / d) * d := by rwa [Nat.div_mul_cancel hd_n]
      exact (mul_dvd_mul_iff_right hd_pos.ne').mp h2
    have hs_nd : s ∣ n / d := by
      have h1 : s * d ∣ s * (n / s) := mul_dvd_mul_left s hd_b
      rw [Nat.mul_div_cancel' hs] at h1
      have h2 : s * d ∣ (n / d) * d := by rwa [Nat.div_mul_cancel hd_n]
      exact (mul_dvd_mul_iff_right hd_pos.ne').mp h2
    have hm_nd : Nat.lcm r s ∣ n / d := Nat.lcm_dvd hr_nd hs_nd
    have hmul : Nat.lcm r s * d ∣ Nat.lcm r s * (n / Nat.lcm r s) := by
      rw [Nat.mul_div_cancel' hm_dvd]
      calc Nat.lcm r s * d ∣ (n / d) * d := mul_dvd_mul_right hm_nd d
        _ = n := Nat.div_mul_cancel hd_n
    exact (mul_dvd_mul_iff_left hm_pos.ne').mp hmul
  · refine Nat.dvd_gcd ?_ ?_
    · refine ⟨Nat.lcm r s / r, ?_⟩
      have h1 : r * (n / Nat.lcm r s * (Nat.lcm r s / r)) = r * (n / r) := by
        rw [Nat.mul_div_cancel' hr]
        calc r * (n / Nat.lcm r s * (Nat.lcm r s / r))
            = n / Nat.lcm r s * (r * (Nat.lcm r s / r)) := by ring
          _ = n / Nat.lcm r s * Nat.lcm r s := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left r s)]
          _ = n := Nat.div_mul_cancel hm_dvd
      exact mul_left_cancel₀ hr_pos.ne' h1.symm
    · refine ⟨Nat.lcm r s / s, ?_⟩
      have h1 : s * (n / Nat.lcm r s * (Nat.lcm r s / s)) = s * (n / s) := by
        rw [Nat.mul_div_cancel' hs]
        calc s * (n / Nat.lcm r s * (Nat.lcm r s / s))
            = n / Nat.lcm r s * (s * (Nat.lcm r s / s)) := by ring
          _ = n / Nat.lcm r s * Nat.lcm r s := by rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right r s)]
          _ = n := Nat.div_mul_cancel hm_dvd
      exact mul_left_cancel₀ hs_pos.ne' h1.symm

private lemma div_lcm_dvd_div_left {n r s : ℕ} (hn : 0 < n) (hr : r ∣ n) (hs : s ∣ n) :
    n / Nat.lcm r s ∣ n / r := by
  rw [← gcd_div_eq_div_lcm hn hr hs]
  exact Nat.gcd_dvd_left _ _

private lemma div_lcm_dvd_div_right {n r s : ℕ} (hn : 0 < n) (hr : r ∣ n) (hs : s ∣ n) :
    n / Nat.lcm r s ∣ n / s := by
  rw [← gcd_div_eq_div_lcm hn hr hs]
  exact Nat.gcd_dvd_right _ _

private lemma div_div_div_lcm {n r s : ℕ} (hn : 0 < n) (hr : r ∣ n) (hs : s ∣ n) :
    (n / s) / (n / Nat.lcm r s) = Nat.lcm r s / s := by
  have hm_dvd : Nat.lcm r s ∣ n := Nat.lcm_dvd hr hs
  have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs hn
  have hg_pos : 0 < n / Nat.lcm r s :=
    Nat.div_pos (Nat.le_of_dvd hn hm_dvd) (Nat.pos_of_dvd_of_pos hm_dvd hn)
  have hg_dvd_b : n / Nat.lcm r s ∣ n / s := div_lcm_dvd_div_right hn hr hs
  have h1 : (n / Nat.lcm r s) * ((n / s) / (n / Nat.lcm r s)) =
      (n / Nat.lcm r s) * (Nat.lcm r s / s) := by
    rw [Nat.mul_div_cancel' hg_dvd_b]
    have h2 : s * (n / s) = s * (n / Nat.lcm r s * (Nat.lcm r s / s)) := by
      rw [Nat.mul_div_cancel' hs]
      calc n = n / Nat.lcm r s * Nat.lcm r s := (Nat.div_mul_cancel hm_dvd).symm
        _ = n / Nat.lcm r s * (s * (Nat.lcm r s / s)) := by
            rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right r s)]
        _ = s * (n / Nat.lcm r s * (Nat.lcm r s / s)) := by ring
    exact mul_left_cancel₀ hs_pos.ne' h2
  exact mul_left_cancel₀ hg_pos.ne' h1

private lemma exists_add_of_castHom_gcd_eq_zero {n a b : ℕ} (hn : 0 < n) (ha : a ∣ n) (hb : b ∣ n)
    {z : ZMod n}
    (hz : ZMod.castHom (dvd_trans (Nat.gcd_dvd_left a b) ha) (ZMod (Nat.gcd a b)) z = 0) :
    ∃ x y : ZMod n,
      ZMod.castHom ha (ZMod a) x = 0 ∧ ZMod.castHom hb (ZMod b) y = 0 ∧ x + y = z := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcast :
      ZMod.castHom (dvd_trans (Nat.gcd_dvd_left a b) ha) (ZMod (Nat.gcd a b)) z =
        ((z.val : ℕ) : ZMod (Nat.gcd a b)) := by
    rw [← map_natCast (ZMod.castHom (dvd_trans (Nat.gcd_dvd_left a b) ha) (ZMod (Nat.gcd a b))),
      ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff] at hz
  obtain ⟨q, hq⟩ := hz
  refine ⟨(a : ZMod n) * ((Nat.gcdA a b * (q : ℤ) : ℤ) : ZMod n),
    (b : ZMod n) * ((Nat.gcdB a b * (q : ℤ) : ℤ) : ZMod n), ?_, ?_, ?_⟩
  · rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · have hbez : (z.val : ℤ) =
        (a : ℤ) * (Nat.gcdA a b * (q : ℤ)) + (b : ℤ) * (Nat.gcdB a b * (q : ℤ)) := by
      have h1 : (z.val : ℤ) = (Nat.gcd a b : ℤ) * (q : ℤ) := by exact_mod_cast hq
      rw [h1, Nat.gcd_eq_gcd_ab a b]
      ring
    have hmod : ((z.val : ℤ) : ZMod n) =
        ((a : ℤ) * (Nat.gcdA a b * (q : ℤ)) + (b : ℤ) * (Nat.gcdB a b * (q : ℤ)) : ℤ) :=
      congrArg (Int.cast : ℤ → ZMod n) hbez
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hmod
    rw [hmod]
    push_cast
    ring

private lemma natCard_zmod_two_mul_eq_zero {g : ℕ} (hg : 0 < g) :
    Nat.card {y : ZMod g // 2 * y = 0} = Nat.gcd 2 g := by
  have : NeZero g := ⟨hg.ne'⟩
  by_cases h2 : 2 ∣ g
  · rw [Nat.gcd_eq_left h2]
    obtain ⟨m, rfl⟩ := h2
    have hm : 0 < m := by omega
    have hne : ((m : ℕ) : ZMod (2 * m)) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have hle : 2 * m ≤ m := Nat.le_of_dvd hm h0
      omega
    have hiff : ∀ y : ZMod (2 * m), 2 * y = 0 ↔ y = 0 ∨ y = (m : ZMod (2 * m)) := by
      intro y
      have hmul : 2 * y = ((2 * y.val : ℕ) : ZMod (2 * m)) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      rw [hmul, ZMod.natCast_eq_zero_iff, mul_dvd_mul_iff_left (by decide : 2 ≠ 0)]
      constructor
      · intro hdvd
        obtain ⟨t, ht⟩ := hdvd
        have hlt : y.val < 2 * m := y.val_lt
        have ht_lt : t < 2 := by nlinarith
        rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
        · left
          rw [← ZMod.natCast_zmod_val y, ht, mul_zero, Nat.cast_zero]
        · right
          rw [← ZMod.natCast_zmod_val y, ht, mul_one]
      · rintro (rfl | rfl)
        · simp
        · rw [ZMod.val_natCast_of_lt (by omega : m < 2 * m)]
    let e : Bool ≃ {y : ZMod (2 * m) // 2 * y = 0} :=
      { toFun := fun b ↦
          if b then ⟨(m : ZMod (2 * m)), (hiff _).mpr (Or.inr rfl)⟩
          else ⟨0, (hiff _).mpr (Or.inl rfl)⟩
        invFun := fun y ↦ decide (y.val ≠ 0)
        left_inv := fun b ↦ by
          cases b with
          | false => simp
          | true => exact decide_eq_true hne
        right_inv := fun ⟨y, hy⟩ ↦ by
          rcases (hiff y).mp hy with rfl | rfl
          · simp
          · apply Subtype.ext
            simp [hne] }
    rw [← Nat.card_congr e]
    simp
  · have hcop : Nat.Coprime 2 g := Nat.prime_two.coprime_iff_not_dvd.mpr h2
    rw [hcop.gcd_eq_one]
    have huniq : ∀ y : ZMod g, 2 * y = 0 → y = 0 := by
      intro y hy
      have hmul : 2 * y = ((2 * y.val : ℕ) : ZMod g) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
      rw [hmul, ZMod.natCast_eq_zero_iff] at hy
      have hg_dvd : g ∣ y.val := hcop.symm.dvd_of_dvd_mul_left hy
      have h0 : y.val = 0 := Nat.eq_zero_of_dvd_of_lt hg_dvd y.val_lt
      rw [← ZMod.natCast_zmod_val y, h0, Nat.cast_zero]
    let e : Unit ≃ {y : ZMod g // 2 * y = 0} :=
      { toFun := fun _ ↦ ⟨0, mul_zero 2⟩
        invFun := fun _ ↦ ()
        left_inv := fun () ↦ rfl
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (huniq y hy).symm }
    rw [← Nat.card_congr e]
    simp

private lemma natCard_zmod_castHom_fiber {b g : ℕ} (hb : 0 < b) (hgb : g ∣ b) (y : ZMod g) :
    Nat.card {x : ZMod b // ZMod.castHom hgb (ZMod g) x = y} = b / g := by
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgb hb
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero g := ⟨hg.ne'⟩
  let e : Fin (b / g) ≃ {x : ZMod b // ZMod.castHom hgb (ZMod g) x = y} :=
    { toFun := fun k ↦
        ⟨((y.val + g * k.val : ℕ) : ZMod b), by
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
            ZMod.natCast_zmod_val]⟩
      invFun := fun ⟨x, _⟩ ↦
        ⟨x.val / g, Nat.div_lt_of_lt_mul (by rw [Nat.mul_div_cancel' hgb]; exact x.val_lt)⟩
      left_inv := fun k ↦ by
        apply Fin.ext
        have hlt : y.val + g * k.val < b := by
          have hk : k.val + 1 ≤ b / g := k.isLt
          have h1 : g * (k.val + 1) ≤ g * (b / g) := Nat.mul_le_mul_left g hk
          rw [Nat.mul_div_cancel' hgb] at h1
          have hy : y.val < g := y.val_lt
          linarith
        change (((y.val + g * k.val : ℕ) : ZMod b).val) / g = k.val
        rw [ZMod.val_natCast_of_lt hlt, Nat.add_mul_div_left _ _ hg, Nat.div_eq_of_lt y.val_lt,
          zero_add]
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        change ((y.val + g * (x.val / g) : ℕ) : ZMod b) = x
        have hmod : x.val % g = y.val := by
          have hcast : ((x.val : ℕ) : ZMod g) = y := by
            rw [← map_natCast (ZMod.castHom hgb (ZMod g)), ZMod.natCast_zmod_val, hx]
          rw [← hcast, ZMod.val_natCast]
        rw [← hmod, Nat.mod_add_div, ZMod.natCast_zmod_val] }
  rw [← Nat.card_congr e, Nat.card_fin]

private lemma natCard_zmod_two_mul_sub_castHom_eq_zero {b g : ℕ} (hb : 0 < b) (hgb : g ∣ b)
    (a : ZMod g) :
    Nat.card {x : ZMod b // 2 * (a - ZMod.castHom hgb (ZMod g) x) = 0} =
      (b / g) * Nat.gcd 2 g := by
  classical
  have hg : 0 < g := Nat.pos_of_dvd_of_pos hgb hb
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero g := ⟨hg.ne'⟩
  let π := ZMod.castHom hgb (ZMod g)
  let e : {x : ZMod b // 2 * (a - π x) = 0} ≃
      Σ y : {y : ZMod g // 2 * y = 0}, {x : ZMod b // π x = a - y.val} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨⟨a - π x, hx⟩, ⟨x, (sub_sub_cancel a (π x)).symm⟩⟩
      invFun := fun ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ ↦ ⟨x, by rw [hx, sub_sub_cancel]; exact hy⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨y, hy⟩, ⟨x, hx⟩⟩ ↦ by
        dsimp only
        have hfst : (⟨a - π x, by rw [hx, sub_sub_cancel]; exact hy⟩ : {y : ZMod g // 2 * y = 0}) =
            ⟨y, hy⟩ := Subtype.ext (by change a - π x = y; rw [hx, sub_sub_cancel])
        have hsub : ∀ {y₁ y₂ : {y : ZMod g // 2 * y = 0}}
            {p₁ : π x = a - y₁.val} {p₂ : π x = a - y₂.val},
            y₁ = y₂ → HEq (⟨x, p₁⟩ : {x : ZMod b // π x = a - y₁.val})
              (⟨x, p₂⟩ : {x : ZMod b // π x = a - y₂.val}) := by
          rintro y₁ _ _ _ rfl
          exact HEq.rfl
        exact Sigma.ext hfst (hsub hfst) }
  let _ : Fintype {y : ZMod g // 2 * y = 0} := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_sigma]
  have hfib : ∀ y : {y : ZMod g // 2 * y = 0},
      Nat.card {x : ZMod b // π x = a - y.val} = b / g :=
    fun y ↦ natCard_zmod_castHom_fiber hb hgb (a - y.val)
  rw [Finset.sum_congr rfl fun y _ ↦ hfib y, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, natCard_zmod_two_mul_eq_zero hg, mul_comm]

private lemma sum_two_pow_mul_odd {m n' r : ℕ} (hn' : Odd n') (hr : r ∣ n') :
    ∑ s ∈ (2 ^ m * n').divisors,
        (Nat.lcm r s / s) * Nat.gcd 2 (2 ^ m * n' / Nat.lcm r s) =
      (2 * m + 1) * ∑ s' ∈ n'.divisors, Nat.lcm r s' / s' := by
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero hn'
  have h2cop : Nat.Coprime 2 n' := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
    have h0 : n' % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    have h1 : n' % 2 = 1 := Nat.odd_iff.mp hn'
    omega
  have hcop : Nat.Coprime (2 ^ m) n' := h2cop.pow_left m
  have hbij :
      ∑ s ∈ (2 ^ m * n').divisors,
          (Nat.lcm r s / s) * Nat.gcd 2 (2 ^ m * n' / Nat.lcm r s) =
        ∑ p ∈ Finset.range (m + 1) ×ˢ n'.divisors,
          (Nat.lcm r (2 ^ p.1 * p.2) / (2 ^ p.1 * p.2)) *
            Nat.gcd 2 (2 ^ m * n' / Nat.lcm r (2 ^ p.1 * p.2)) := by
    refine (Finset.sum_bij (fun p _ ↦ 2 ^ p.1 * p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨ha, hs'⟩
      have ha_le : p.1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hs'_dvd : p.2 ∣ n' := (Nat.mem_divisors.mp hs').1
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul (Nat.pow_dvd_pow 2 ha_le) hs'_dvd, by positivity⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hs₁⟩
      rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hs₂⟩
      have hs₁_dvd : p₁.2 ∣ n' := (Nat.mem_divisors.mp hs₁).1
      have hs₂_dvd : p₂.2 ∣ n' := (Nat.mem_divisors.mp hs₂).1
      have hcop12 : Nat.Coprime (2 ^ p₁.1) p₂.2 :=
        (h2cop.pow_left p₁.1).coprime_dvd_right hs₂_dvd
      have hcop21 : Nat.Coprime (2 ^ p₂.1) p₁.2 :=
        (h2cop.pow_left p₂.1).coprime_dvd_right hs₁_dvd
      have hpow_eq : 2 ^ p₁.1 = 2 ^ p₂.1 := Nat.dvd_antisymm
        (hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right (2 ^ p₁.1) p₁.2))
        (hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right (2 ^ p₂.1) p₂.2))
      have ha_eq : p₁.1 = p₂.1 := Nat.pow_right_injective (by decide : 1 < 2) hpow_eq
      have hs_eq : p₁.2 = p₂.2 :=
        mul_left_cancel₀ (by positivity : 2 ^ p₁.1 ≠ 0) (ha_eq ▸ heq)
      exact Prod.ext ha_eq hs_eq
    · intro s hs
      have hs_dvd : s ∣ 2 ^ m * n' := (Nat.mem_divisors.mp hs).1
      have hgcd_dvd : Nat.gcd s (2 ^ m) ∣ 2 ^ m := Nat.gcd_dvd_right s (2 ^ m)
      obtain ⟨a, ha_le, ha_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hgcd_dvd
      have h2a_dvd_s : 2 ^ a ∣ s := ha_eq ▸ Nat.gcd_dvd_left s (2 ^ m)
      set s' := s / 2 ^ a
      have hs_eq : 2 ^ a * s' = s := Nat.mul_div_cancel' h2a_dvd_s
      have hodd_s' : ¬ 2 ∣ s' := by
        intro h2s'
        have ha_lt : a < m ∨ a = m := lt_or_eq_of_le ha_le
        rcases ha_lt with hlt | ham
        · have h2a1_dvd_s : 2 ^ (a + 1) ∣ s := by
            rw [← hs_eq, pow_succ]
            exact mul_dvd_mul_left (2 ^ a) h2s'
          have h2a1_dvd_2m : 2 ^ (a + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 hlt
          have h2a1_dvd_gcd : 2 ^ (a + 1) ∣ 2 ^ a :=
            ha_eq ▸ Nat.dvd_gcd h2a1_dvd_s h2a1_dvd_2m
          have hle : 2 ^ (a + 1) ≤ 2 ^ a := Nat.le_of_dvd (by positivity) h2a1_dvd_gcd
          have hgt : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a)
          omega
        · have h2m1_dvd : 2 ^ (m + 1) ∣ 2 ^ m * n' := by
            refine dvd_trans ?_ hs_dvd
            rw [← hs_eq, ham, pow_succ]
            exact mul_dvd_mul_left (2 ^ m) h2s'
          rw [pow_succ, mul_dvd_mul_iff_left (by positivity : 2 ^ m ≠ 0)] at h2m1_dvd
          exact (Nat.prime_two.coprime_iff_not_dvd.mp h2cop) h2m1_dvd
      have hs'_dvd_n' : s' ∣ n' := by
        have hcop_s' : Nat.Coprime s' (2 ^ m) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_s').symm.pow_right m
        exact hcop_s'.dvd_of_dvd_mul_left (dvd_trans (hs_eq ▸ dvd_mul_left s' (2 ^ a)) hs_dvd)
      exact ⟨(a, s'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha_le),
        Nat.mem_divisors.mpr ⟨hs'_dvd_n', hn'_pos.ne'⟩⟩, hs_eq⟩
  rw [hbij, Finset.sum_product]
  have hterm : ∀ a ∈ Finset.range (m + 1), ∀ s' ∈ n'.divisors,
      (Nat.lcm r (2 ^ a * s') / (2 ^ a * s')) * Nat.gcd 2 (2 ^ m * n' / Nat.lcm r (2 ^ a * s')) =
        Nat.gcd 2 (2 ^ (m - a)) * (Nat.lcm r s' / s') := by
    intro a ha s' hs'
    have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hs'_dvd : s' ∣ n' := (Nat.mem_divisors.mp hs').1
    have hlcm_dvd : Nat.lcm r s' ∣ n' := Nat.lcm_dvd hr hs'_dvd
    have hcop_a : Nat.Coprime (2 ^ a) n' := hcop.coprime_dvd_left (Nat.pow_dvd_pow 2 ha_le)
    have hlcm_eq : Nat.lcm r (2 ^ a * s') = 2 ^ a * Nat.lcm r s' := by
      refine Nat.dvd_antisymm ?_ ?_
      · exact Nat.lcm_dvd (dvd_mul_of_dvd_right (Nat.dvd_lcm_left r s') _)
          (mul_dvd_mul_left (2 ^ a) (Nat.dvd_lcm_right r s'))
      · have h1 : 2 ^ a ∣ Nat.lcm r (2 ^ a * s') :=
          dvd_trans (dvd_mul_right (2 ^ a) s') (Nat.dvd_lcm_right r (2 ^ a * s'))
        have h2 : Nat.lcm r s' ∣ Nat.lcm r (2 ^ a * s') :=
          Nat.lcm_dvd (Nat.dvd_lcm_left _ _)
            (dvd_trans (dvd_mul_left s' (2 ^ a)) (Nat.dvd_lcm_right _ _))
        exact (hcop_a.coprime_dvd_right hlcm_dvd).mul_dvd_of_dvd_of_dvd h1 h2
    have hdiv1 : Nat.lcm r (2 ^ a * s') / (2 ^ a * s') = Nat.lcm r s' / s' := by
      rw [hlcm_eq, Nat.mul_div_mul_left _ _ (by positivity : 0 < 2 ^ a)]
    have hdiv2 : 2 ^ m * n' / Nat.lcm r (2 ^ a * s') = 2 ^ (m - a) * (n' / Nat.lcm r s') := by
      rw [hlcm_eq]
      have hpow : 2 ^ m = 2 ^ a * 2 ^ (m - a) := by rw [← pow_add, Nat.add_sub_of_le ha_le]
      rw [hpow, mul_assoc, Nat.mul_div_mul_left _ _ (by positivity : 0 < 2 ^ a),
        Nat.mul_div_assoc _ hlcm_dvd]
    have hgcd_eq : Nat.gcd 2 (2 ^ (m - a) * (n' / Nat.lcm r s')) = Nat.gcd 2 (2 ^ (m - a)) := by
      rw [Nat.gcd_comm,
        (h2cop.coprime_dvd_right (Nat.div_dvd_of_dvd hlcm_dvd)).symm.gcd_mul_right_cancel _,
        Nat.gcd_comm]
    rw [hdiv1, hdiv2, hgcd_eq, mul_comm]
  calc ∑ a ∈ Finset.range (m + 1),
        ∑ s' ∈ n'.divisors,
          (Nat.lcm r (2 ^ a * s') / (2 ^ a * s')) *
            Nat.gcd 2 (2 ^ m * n' / Nat.lcm r (2 ^ a * s'))
      = ∑ a ∈ Finset.range (m + 1),
          ∑ s' ∈ n'.divisors, Nat.gcd 2 (2 ^ (m - a)) * (Nat.lcm r s' / s') :=
        Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun s' hs' ↦ hterm a ha s' hs'
    _ = (∑ a ∈ Finset.range (m + 1), Nat.gcd 2 (2 ^ (m - a))) *
          ∑ s' ∈ n'.divisors, Nat.lcm r s' / s' := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (2 * m + 1) * ∑ s' ∈ n'.divisors, Nat.lcm r s' / s' := by
        congr 1
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.gcd_one_right]
        have hlt : ∀ a ∈ Finset.range m, Nat.gcd 2 (2 ^ (m - a)) = 2 := by
          intro a ha
          have hpos : 0 < m - a := by have := Finset.mem_range.mp ha; omega
          exact Nat.gcd_eq_left (dvd_pow_self 2 hpos.ne')
        rw [Finset.sum_congr rfl hlt, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

private lemma sum_lcm_prime_div {n p : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ∑ s ∈ n.divisors, Nat.lcm p s / s =
      ArithmeticFunction.sigma 0 n +
        (p - 1) * ArithmeticFunction.sigma 0 (n / p ^ (n.factorization p)) := by
  have hsplit : ∀ s ∈ n.divisors,
      Nat.lcm p s / s = 1 + if ¬ p ∣ s then p - 1 else 0 := by
    intro s hs
    have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs).1 hn
    by_cases hps : p ∣ s
    · simp only [hps, not_true_eq_false, ↓reduceIte, add_zero, Nat.lcm_eq_right hps,
        Nat.div_self hs_pos]
    · simp only [hps, not_false_eq_true, ↓reduceIte]
      have hcop : Nat.Coprime p s := hp.coprime_iff_not_dvd.mpr hps
      rw [hcop.lcm_eq_mul, Nat.mul_div_cancel _ hs_pos]
      have hp1 : 1 ≤ p := hp.one_lt.le
      omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← ArithmeticFunction.sigma_zero_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_comm _ (p - 1)]
  congr 2
  rw [ArithmeticFunction.sigma_zero_apply]
  congr 1
  ext s
  simp only [Finset.mem_filter, Nat.mem_divisors]
  set e := n.factorization p
  have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hquot_ne : n / p ^ e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) hpe_pos).ne'
  have hp_not_dvd_quot : ¬ p ∣ n / p ^ e := Nat.not_dvd_ordCompl hp hn.ne'
  constructor
  · rintro ⟨⟨hs_dvd, _⟩, hps⟩
    refine ⟨?_, hquot_ne⟩
    have hcop : Nat.Coprime s (p ^ e) := (hp.coprime_iff_not_dvd.mpr hps).symm.pow_right e
    have hs_mul : s ∣ p ^ e * (n / p ^ e) := by rwa [Nat.mul_div_cancel' hpe_dvd]
    exact hcop.dvd_of_dvd_mul_left hs_mul
  · rintro ⟨hs_dvd, _⟩
    exact ⟨⟨dvd_trans hs_dvd (Nat.div_dvd_of_dvd hpe_dvd), hn.ne'⟩,
      fun hps ↦ hp_not_dvd_quot (dvd_trans hps hs_dvd)⟩

private lemma sum_two_pow_geom (k : ℕ) :
    ∑ a ∈ Finset.range (k + 1), 2 ^ a = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

private lemma sum_two_pow_weighted (k : ℕ) :
    ∑ m ∈ Finset.range k, (m + 1 : ℚ) * (2 : ℚ) ^ (m + 1) =
      ((k : ℚ) - 1) * (2 : ℚ) ^ (k + 1) + 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

end PrivateHelpers

/-! ### 2. Normality of Subgroups of `DihedralGroup n` -/

section Normality

/-- Every subgroup contained in the rotation subgroup `TauCeti.dihedralRotations n` is normal in
`DihedralGroup n` (for every $n \in \mathbb{N}$). -/
theorem normal_of_le_rotations {n : ℕ} {H : Subgroup (DihedralGroup n)}
    (hH : H ≤ TauCeti.dihedralRotations n) : H.Normal := by
  refine ⟨fun h hh g ↦ ?_⟩
  rcases TauCeti.mem_dihedralRotations_iff.mp (hH hh) with ⟨i, rfl⟩
  cases g with
  | r j =>
    have hconj : r j * r i * (r j)⁻¹ = r i := by
      rw [inv_r, r_mul_r, r_mul_r, add_neg_cancel_comm]
    rwa [hconj]
  | sr j =>
    rw [TauCeti.conj_eq_inv_of_notMem_dihedralRotations (TauCeti.sr_notMem_dihedralRotations j)
      (TauCeti.r_mem_dihedralRotations i)]
    exact H.inv_mem hh

/-- For $0 < n$ and $d \mid n$, the dihedral subgroup `dihedralSubgroup n d j` is normal in
`DihedralGroup n` if and only if $(n / d) \mid 2$. -/
theorem normal_dihedralSubgroup_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) (j : ZMod n) :
    (dihedralSubgroup n d j).Normal ↔ (n / d) ∣ 2 := by
  let π := ZMod.castHom (Nat.div_dvd_of_dvd hd) (ZMod (n / d))
  constructor
  · intro hnorm
    have hmem := hnorm.conj_mem _ (sr_mem_dihedralSubgroup n d j) (r 1)
    have hconj : r (1 : ZMod n) * sr j * (r (1 : ZMod n))⁻¹ = sr (j - 2) := by
      rw [inv_r, r_mul_sr, sr_mul_r]
      congr 1
      ring
    rw [hconj, mem_dihedralSubgroup_sr_iff hn hd] at hmem
    have hsub : π j - π 2 = π j := by simpa only [map_sub] using hmem
    have h0 : π 2 = 0 := sub_eq_self.mp hsub
    have h2 : ((2 : ℕ) : ZMod (n / d)) = 0 := by
      rw [← map_natCast π]
      simpa only [Nat.cast_ofNat] using h0
    exact (ZMod.natCast_eq_zero_iff 2 (n / d)).mp h2
  · intro hdiv2
    have h2 : (2 : ZMod (n / d)) = 0 := by
      simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff 2 (n / d)).mpr hdiv2
    refine ⟨fun x hx g ↦ ?_⟩
    rcases x with i | k <;> rcases g with a | a
    · rw [mem_dihedralSubgroup_r_iff hn hd] at hx
      have hconj : r a * r i * (r a)⁻¹ = r i := by
        rw [inv_r, r_mul_r, r_mul_r, add_neg_cancel_comm]
      rw [hconj, mem_dihedralSubgroup_r_iff hn hd]
      exact hx
    · rw [mem_dihedralSubgroup_r_iff hn hd] at hx
      have hconj : sr a * r i * (sr a)⁻¹ = r (-i) := by
        rw [inv_sr, sr_mul_r, sr_mul_sr]
        congr 1
        ring
      rw [hconj, mem_dihedralSubgroup_r_iff hn hd, map_neg]
      exact neg_eq_zero.mpr hx
    · rw [mem_dihedralSubgroup_sr_iff hn hd] at hx
      have hconj : r a * sr k * (r a)⁻¹ = sr (k - 2 * a) := by
        rw [inv_r, r_mul_sr, sr_mul_r]
        congr 1
        ring
      rw [hconj, mem_dihedralSubgroup_sr_iff hn hd]
      change π (k - 2 * a) = π j
      rw [map_sub, map_mul, map_ofNat, h2, zero_mul, sub_zero]
      exact hx
    · rw [mem_dihedralSubgroup_sr_iff hn hd] at hx
      have hconj : sr a * sr k * (sr a)⁻¹ = sr (2 * a - k) := by
        rw [inv_sr, sr_mul_sr, r_mul_sr]
        congr 1
        ring
      rw [hconj, mem_dihedralSubgroup_sr_iff hn hd]
      change π (2 * a - k) = π j
      rw [map_sub, map_mul, map_ofNat, h2, zero_mul, zero_sub, hx]
      have hadd : π j + π j = 0 := by rw [← two_mul, h2, zero_mul]
      exact neg_eq_of_add_eq_zero_left hadd

private def normalSublatticeEquivSubtype (n : ℕ) :
    Subgroup.normalSublattice (DihedralGroup n) ≃
      {H : Subgroup (DihedralGroup n) // H.Normal} where
  toFun N := ⟨N.val, Subgroup.mem_normalSublattice_iff.mp N.property⟩
  invFun N := ⟨N.val, Subgroup.mem_normalSublattice_iff.mpr N.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For every odd natural number $n$, `DihedralGroup n` has exactly $\sigma_0(n) + 1$ normal
subgroups (the $\sigma_0(n)$ rotation subgroups together with `⊤`). -/
theorem card_normalSublattice_of_odd {n : ℕ} (hn : Odd n) :
    Nat.card (Subgroup.normalSublattice (DihedralGroup n)) = ArithmeticFunction.sigma 0 n + 1 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero hn
  rw [Nat.card_congr (normalSublatticeEquivSubtype n),
    natCard_subgroups_split hpos (fun H ↦ H.Normal) (fun _ ↦ normal_of_le_rotations)]
  congr 1
  have hterm : ∀ d ∈ n.divisors,
      Nat.card {j₀ : ZMod (n / d) // (dihedralSubgroup n d (j₀.val : ZMod n)).Normal} =
        if d = n then 1 else 0 := by
    intro d hd
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hpos hd_dvd)
      (Nat.pos_of_dvd_of_pos hd_dvd hpos)
    have : NeZero (n / d) := ⟨hdiv_pos.ne'⟩
    simp_rw [normal_dihedralSubgroup_iff hpos hd_dvd]
    by_cases hdn : d = n
    · subst hdn
      simp only [↓reduceIte]
      have hcard1 : ∀ m : ℕ, m = 1 → Nat.card {j₀ : ZMod m // m ∣ 2} = 1 := by
        rintro _ rfl
        exact (Nat.card_congr
          ⟨(Subtype.val : {j₀ : ZMod 1 // (1 : ℕ) ∣ 2} → ZMod 1),
            fun x ↦ ⟨x, one_dvd 2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Nat.card_zmod 1)
      exact hcard1 _ (Nat.div_self hpos)
    · simp only [hdn, ↓reduceIte]
      have hndvd : ¬ (n / d) ∣ 2 := by
        intro h2
        have hodd_div : Odd (n / d) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hd_dvd)
        have h1 : n / d = 1 := by
          rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2'
          · exact h1
          · exfalso
            rw [h2'] at hodd_div
            exact (by decide : ¬ Odd 2) hodd_div
        have hmul := Nat.mul_div_cancel' hd_dvd
        rw [h1, mul_one] at hmul
        exact hdn hmul
      have : IsEmpty {j₀ : ZMod (n / d) // (n / d) ∣ 2} := ⟨fun x ↦ hndvd x.property⟩
      exact Nat.card_of_isEmpty
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Nat.mem_divisors_self n hpos.ne', ↓reduceIte]

/-- For every positive even natural number $n$, `DihedralGroup n` has exactly $\sigma_0(n) + 3$
normal subgroups (the $\sigma_0(n)$ rotation subgroups, `⊤`, and the two index-$2$ dihedral
subgroups). -/
theorem card_normalSublattice_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    Nat.card (Subgroup.normalSublattice (DihedralGroup n)) = ArithmeticFunction.sigma 0 n + 3 := by
  rw [Nat.card_congr (normalSublatticeEquivSubtype n),
    natCard_subgroups_split hn (fun H ↦ H.Normal) (fun _ ↦ normal_of_le_rotations)]
  congr 1
  obtain ⟨m, rfl⟩ := heven
  have hm_pos : 0 < m := by omega
  have h2m_eq : m + m = 2 * m := (two_mul m).symm
  have hne : m + m ≠ m := by omega
  have hmem1 : m + m ∈ (m + m).divisors := Nat.mem_divisors_self _ hn.ne'
  have hmem2 : m ∈ (m + m).divisors := Nat.mem_divisors.mpr ⟨⟨2, by omega⟩, hn.ne'⟩
  have hterm : ∀ d ∈ (m + m).divisors,
      Nat.card {j₀ : ZMod ((m + m) / d) //
          (dihedralSubgroup (m + m) d (j₀.val : ZMod (m + m))).Normal} =
        if d = m + m then 1 else if d = m then 2 else 0 := by
    intro d hd
    have hd_dvd : d ∣ m + m := (Nat.mem_divisors.mp hd).1
    have hdiv_pos : 0 < (m + m) / d :=
      Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hn)
    have : NeZero ((m + m) / d) := ⟨hdiv_pos.ne'⟩
    simp_rw [normal_dihedralSubgroup_iff hn hd_dvd]
    by_cases h1 : d = m + m
    · subst h1
      simp only [↓reduceIte]
      have hcard1 : ∀ k : ℕ, k = 1 → Nat.card {j₀ : ZMod k // k ∣ 2} = 1 := by
        rintro _ rfl
        exact (Nat.card_congr
          ⟨(Subtype.val : {j₀ : ZMod 1 // (1 : ℕ) ∣ 2} → ZMod 1),
            fun x ↦ ⟨x, one_dvd 2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Nat.card_zmod 1)
      exact hcard1 _ (Nat.div_self hn)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : d = m
      · have hdiv2 : (m + m) / d = 2 := by rw [h2, h2m_eq, Nat.mul_div_cancel _ hm_pos]
        rw [show (if d = m then 2 else 0) = 2 by simp [h2]]
        have hcard2 : ∀ k : ℕ, k = 2 → Nat.card {j₀ : ZMod k // k ∣ 2} = 2 := by
          rintro _ rfl
          exact (Nat.card_congr
            ⟨(Subtype.val : {j₀ : ZMod 2 // (2 : ℕ) ∣ 2} → ZMod 2),
              fun x ↦ ⟨x, dvd_refl 2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Nat.card_zmod 2)
        exact hcard2 _ hdiv2
      · simp only [h2, ↓reduceIte]
        have hndvd : ¬ ((m + m) / d) ∣ 2 := by
          intro hdiv
          rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with hq1 | hq2
          · have hmul := Nat.mul_div_cancel' hd_dvd
            rw [hq1, mul_one] at hmul
            exact h1 hmul
          · have hmul := Nat.mul_div_cancel' hd_dvd
            rw [hq2] at hmul
            exact h2 (by omega)
        have : IsEmpty {j₀ : ZMod ((m + m) / d) // ((m + m) / d) ∣ 2} :=
          ⟨fun x ↦ hndvd x.property⟩
        exact Nat.card_of_isEmpty
  rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hmem1]
  have hmem2' : m ∈ (m + m).divisors.erase (m + m) := Finset.mem_erase.mpr ⟨hne.symm, hmem2⟩
  rw [← Finset.add_sum_erase _ _ hmem2']
  simp only [↓reduceIte, hne.symm]
  have hrest : ∑ x ∈ ((m + m).divisors.erase (m + m)).erase m,
      (if x = m + m then 1 else if x = m then 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx1 : x ≠ m := (Finset.mem_erase.mp hx).1
    have hx2 : x ≠ m + m := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp only [hx1, hx2, ↓reduceIte]
  rw [hrest, add_zero]

/-- For every $1 \le k$, `DihedralGroup (2 ^ k)` has exactly $k + 4$ normal subgroups. -/
theorem card_normalSublattice_two_pow {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (Subgroup.normalSublattice (DihedralGroup (2 ^ k))) = k + 4 := by
  have heven : Even (2 ^ k) := by
    refine ⟨2 ^ (k - 1), ?_⟩
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ', two_mul]
  rw [card_normalSublattice_of_even (by positivity) heven, ArithmeticFunction.sigma_zero_apply,
    Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]

end Normality

/-! ### 3. Binary Subgroup Permutability in `DihedralGroup n` -/

section BinaryPermutability

private lemma exists_add_of_castHom_div_lcm_eq_zero {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) {w : ZMod n}
    (hw : ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hd₁ hd₂))
        (ZMod (n / Nat.lcm d₁ d₂)) w = 0) :
    ∃ x y : ZMod n,
      ZMod.castHom (Nat.div_dvd_of_dvd hd₁) (ZMod (n / d₁)) x = 0 ∧
        ZMod.castHom (Nat.div_dvd_of_dvd hd₂) (ZMod (n / d₂)) y = 0 ∧ x + y = w := by
  have hgcd := gcd_div_eq_div_lcm hn hd₁ hd₂
  have hw' : ZMod.castHom
      (dvd_trans (Nat.gcd_dvd_left (n / d₁) (n / d₂)) (Nat.div_dvd_of_dvd hd₁))
      (ZMod (Nat.gcd (n / d₁) (n / d₂))) w = 0 := by
    have : ∀ {g₁ g₂ : ℕ} (h₁ : g₁ ∣ n) (h₂ : g₂ ∣ n) (heq : g₁ = g₂),
        ZMod.castHom h₁ (ZMod g₁) w = 0 → ZMod.castHom h₂ (ZMod g₂) w = 0 := by
      rintro g₁ _ _ _ rfl h0; exact h0
    exact this (Nat.div_dvd_of_dvd (Nat.lcm_dvd hd₁ hd₂)) _ hgcd.symm hw
  exact exists_add_of_castHom_gcd_eq_zero hn (Nat.div_dvd_of_dvd hd₁) (Nat.div_dvd_of_dvd hd₂) hw'

private lemma castHom_div_lcm_eq_comp_left {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (x : ZMod n) :
    ZMod.castHom (div_lcm_dvd_div_left hn hd₁ hd₂) (ZMod (n / Nat.lcm d₁ d₂))
        (ZMod.castHom (Nat.div_dvd_of_dvd hd₁) (ZMod (n / d₁)) x) =
      ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / Nat.lcm d₁ d₂)) x := by
  change (ZMod.castHom (div_lcm_dvd_div_left hn hd₁ hd₂) (ZMod (n / Nat.lcm d₁ d₂))).comp
      (ZMod.castHom (Nat.div_dvd_of_dvd hd₁) (ZMod (n / d₁))) x = _
  rw [ZMod.castHom_comp]

private lemma castHom_div_lcm_eq_comp_right {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (x : ZMod n) :
    ZMod.castHom (div_lcm_dvd_div_right hn hd₁ hd₂) (ZMod (n / Nat.lcm d₁ d₂))
        (ZMod.castHom (Nat.div_dvd_of_dvd hd₂) (ZMod (n / d₂)) x) =
      ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / Nat.lcm d₁ d₂)) x := by
  change (ZMod.castHom (div_lcm_dvd_div_right hn hd₁ hd₂) (ZMod (n / Nat.lcm d₁ d₂))).comp
      (ZMod.castHom (Nat.div_dvd_of_dvd hd₂) (ZMod (n / d₂))) x = _
  rw [ZMod.castHom_comp]

private lemma mem_mul_dihedralSubgroup_r_iff {n d₁ d₂ m : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (hm : m = Nat.lcm d₁ d₂) (i j z : ZMod n) :
    r z ∈ (dihedralSubgroup n d₁ i : Set (DihedralGroup n)) *
        (dihedralSubgroup n d₂ j : Set (DihedralGroup n)) ↔
      ZMod.castHom (Nat.div_dvd_of_dvd (hm ▸ Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / m)) z = 0 ∨
        ZMod.castHom (Nat.div_dvd_of_dvd (hm ▸ Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / m)) z =
          ZMod.castHom (Nat.div_dvd_of_dvd (hm ▸ Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / m)) (j - i) := by
  subst hm
  let πa := ZMod.castHom (Nat.div_dvd_of_dvd hd₁) (ZMod (n / d₁))
  let πb := ZMod.castHom (Nat.div_dvd_of_dvd hd₂) (ZMod (n / d₂))
  let πg := ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / Nat.lcm d₁ d₂))
  have hπa := castHom_div_lcm_eq_comp_left hn hd₁ hd₂
  have hπb := castHom_div_lcm_eq_comp_right hn hd₁ hd₂
  constructor
  · rintro ⟨h, hh, k, hk, hmul⟩
    rcases h with x | x <;> rcases k with y | y
    · rw [SetLike.mem_coe, mem_dihedralSubgroup_r_iff hn hd₁] at hh
      rw [SetLike.mem_coe, mem_dihedralSubgroup_r_iff hn hd₂] at hk
      have hz : x + y = z := r.inj (by simpa only [r_mul_r] using hmul)
      left
      rw [← hz, map_add, ← hπa x, ← hπb y, hh, hk, map_zero, map_zero, add_zero]
    · simp only [r_mul_sr, reduceCtorEq] at hmul
    · simp only [sr_mul_r, reduceCtorEq] at hmul
    · rw [SetLike.mem_coe, mem_dihedralSubgroup_sr_iff hn hd₁] at hh
      rw [SetLike.mem_coe, mem_dihedralSubgroup_sr_iff hn hd₂] at hk
      have hz : y - x = z := r.inj (by simpa only [sr_mul_sr] using hmul)
      right
      rw [← hz, map_sub, map_sub, ← hπb y, ← hπa x, hh, hk, hπb j, hπa i]
  · rintro (h0 | hdiff)
    · obtain ⟨x, y, hx, hy, hxy⟩ := exists_add_of_castHom_div_lcm_eq_zero hn hd₁ hd₂ h0
      exact ⟨r x, (mem_dihedralSubgroup_r_iff hn hd₁ i x).mpr hx,
        r y, (mem_dihedralSubgroup_r_iff hn hd₂ j y).mpr hy, by dsimp only; rw [r_mul_r, hxy]⟩
    · have hsub0 : πg (z - (j - i)) = 0 := by rw [map_sub, hdiff, sub_self]
      obtain ⟨x, y, hx, hy, hxy⟩ := exists_add_of_castHom_div_lcm_eq_zero hn hd₁ hd₂ hsub0
      refine ⟨sr (i - x), ?_, sr (j + y), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_dihedralSubgroup_sr_iff hn hd₁]
        change πa (i - x) = πa i
        rw [map_sub, hx, sub_zero]
      · rw [SetLike.mem_coe, mem_dihedralSubgroup_sr_iff hn hd₂]
        change πb (j + y) = πb j
        rw [map_add, hy, add_zero]
      · dsimp only
        rw [sr_mul_sr]
        congr 1
        calc j + y - (i - x) = (x + y) + (j - i) := by ring
          _ = z - (j - i) + (j - i) := by rw [hxy]
          _ = z := sub_add_cancel z (j - i)

private lemma mem_mul_dihedralSubgroup_sr_iff {n d₁ d₂ m : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (hm : m = Nat.lcm d₁ d₂) (i j z : ZMod n) :
    sr z ∈ (dihedralSubgroup n d₁ i : Set (DihedralGroup n)) *
        (dihedralSubgroup n d₂ j : Set (DihedralGroup n)) ↔
      ZMod.castHom (Nat.div_dvd_of_dvd (hm ▸ Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / m)) z =
          ZMod.castHom (Nat.div_dvd_of_dvd (hm ▸ Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / m)) j ∨
        ZMod.castHom (Nat.div_dvd_of_dvd (hm ▸ Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / m)) z =
          ZMod.castHom (Nat.div_dvd_of_dvd (hm ▸ Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / m)) i := by
  subst hm
  let πa := ZMod.castHom (Nat.div_dvd_of_dvd hd₁) (ZMod (n / d₁))
  let πb := ZMod.castHom (Nat.div_dvd_of_dvd hd₂) (ZMod (n / d₂))
  let πg := ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hd₁ hd₂)) (ZMod (n / Nat.lcm d₁ d₂))
  have hπa := castHom_div_lcm_eq_comp_left hn hd₁ hd₂
  have hπb := castHom_div_lcm_eq_comp_right hn hd₁ hd₂
  constructor
  · rintro ⟨h, hh, k, hk, hmul⟩
    rcases h with x | x <;> rcases k with y | y
    · simp only [r_mul_r, reduceCtorEq] at hmul
    · rw [SetLike.mem_coe, mem_dihedralSubgroup_r_iff hn hd₁] at hh
      rw [SetLike.mem_coe, mem_dihedralSubgroup_sr_iff hn hd₂] at hk
      have hz : y - x = z := sr.inj (by simpa only [r_mul_sr] using hmul)
      left
      rw [← hz, map_sub, ← hπb y, ← hπa x, hh, hk, map_zero, sub_zero, hπb j]
    · rw [SetLike.mem_coe, mem_dihedralSubgroup_sr_iff hn hd₁] at hh
      rw [SetLike.mem_coe, mem_dihedralSubgroup_r_iff hn hd₂] at hk
      have hz : x + y = z := sr.inj (by simpa only [sr_mul_r] using hmul)
      right
      rw [← hz, map_add, ← hπa x, ← hπb y, hh, hk, map_zero, add_zero, hπa i]
    · simp only [sr_mul_sr, reduceCtorEq] at hmul
  · rintro (hjz | hiz)
    · have hsub0 : πg (j - z) = 0 := by rw [map_sub, hjz, sub_self]
      obtain ⟨x, y, hx, hy, hxy⟩ := exists_add_of_castHom_div_lcm_eq_zero hn hd₁ hd₂ hsub0
      refine ⟨r x, (mem_dihedralSubgroup_r_iff hn hd₁ i x).mpr hx, sr (j - y), ?_, ?_⟩
      · rw [SetLike.mem_coe, mem_dihedralSubgroup_sr_iff hn hd₂]
        change πb (j - y) = πb j
        rw [map_sub, hy, sub_zero]
      · dsimp only
        rw [r_mul_sr]
        congr 1
        calc j - y - x = j - (x + y) := by ring
          _ = j - (j - z) := by rw [hxy]
          _ = z := sub_sub_cancel j z
    · have hsub0 : πg (z - i) = 0 := by rw [map_sub, hiz, sub_self]
      obtain ⟨x, y, hx, hy, hxy⟩ := exists_add_of_castHom_div_lcm_eq_zero hn hd₁ hd₂ hsub0
      refine ⟨sr (i + x), ?_, r y, (mem_dihedralSubgroup_r_iff hn hd₂ j y).mpr hy, ?_⟩
      · rw [SetLike.mem_coe, mem_dihedralSubgroup_sr_iff hn hd₁]
        change πa (i + x) = πa i
        rw [map_add, hx, add_zero]
      · dsimp only
        rw [sr_mul_r]
        congr 1
        calc i + x + y = i + (x + y) := by ring
          _ = i + (z - i) := by rw [hxy]
          _ = z := add_sub_cancel i z

/-- **Binary subgroup permutability criterion in finite dihedral groups**: for $0 < n$,
$r \mid n$, $s \mid n$, and $i, j \in \mathbb{Z}/n\mathbb{Z}$, the dihedral subgroups
`dihedralSubgroup n r i` and `dihedralSubgroup n s j` permute if and only if
$2(i - j) \equiv 0 \pmod{n / \mathrm{lcm}(r, s)}$. -/
theorem arePermutable_dihedralSubgroup_iff {n r s : ℕ} (hn : 0 < n) (hr : r ∣ n) (hs : s ∣ n)
    (i j : ZMod n) :
    Subgroup.ArePermutable (dihedralSubgroup n r i) (dihedralSubgroup n s j) ↔
      ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hr hs))
        (ZMod (n / Nat.lcm r s)) (2 * (i - j)) = 0 := by
  let πg := ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hr hs)) (ZMod (n / Nat.lcm r s))
  constructor
  · intro hperm
    have hmem : DihedralGroup.r (j - i) ∈
        (dihedralSubgroup n s j : Set (DihedralGroup n)) *
          (dihedralSubgroup n r i : Set (DihedralGroup n)) := by
      rw [← hperm]
      exact ⟨sr i, sr_mem_dihedralSubgroup n r i, sr j, sr_mem_dihedralSubgroup n s j,
        sr_mul_sr i j⟩
    rcases (mem_mul_dihedralSubgroup_r_iff hn hs hr (Nat.lcm_comm r s) j i (j - i)).mp hmem with
        h0 | heq
    · change πg (2 * (i - j)) = 0
      have hji : πg (j - i) = 0 := h0
      have hij : πg (i - j) = 0 := by
        have : i - j = -(j - i) := by ring
        rw [this, map_neg, hji, neg_zero]
      rw [map_mul, hij, mul_zero]
    · change πg (2 * (i - j)) = 0
      have hji : πg (j - i) = πg (i - j) := heq
      have hsub : πg (i - j) - πg (j - i) = 0 := sub_eq_zero.mpr hji.symm
      rw [← map_sub] at hsub
      have h2 : i - j - (j - i) = 2 * (i - j) := by ring
      rwa [h2] at hsub
  · intro h2
    have hji : πg (j - i) = πg (i - j) := by
      have hsub : πg (i - j - (j - i)) = 0 := by
        have h : i - j - (j - i) = 2 * (i - j) := by ring
        rw [h]
        exact h2
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub.symm
    rw [Subgroup.arePermutable_iff]
    ext g
    rcases g with z | z
    · rw [mem_mul_dihedralSubgroup_r_iff hn hr hs rfl i j z,
        mem_mul_dihedralSubgroup_r_iff hn hs hr (Nat.lcm_comm r s) j i z]
      change (πg z = 0 ∨ πg z = πg (j - i)) ↔ (πg z = 0 ∨ πg z = πg (i - j))
      rw [hji]
    · rw [mem_mul_dihedralSubgroup_sr_iff hn hr hs rfl i j z,
        mem_mul_dihedralSubgroup_sr_iff hn hs hr (Nat.lcm_comm r s) j i z]
      exact or_comm

end BinaryPermutability

/-! ### 4. Permutable-Partner Counts in `DihedralGroup n` -/

section PermutableSubgroupSet

/-- Every rotation subgroup $H \le \mathrm{TauCeti.dihedralRotations}\ n$ ($0 < n$) permutes with
all $\sigma_1(n) + \sigma_0(n)$ subgroups of `DihedralGroup n`. -/
theorem natCard_permutableSubgroupSet_of_le_rotations {n : ℕ} (hn : 0 < n)
    {H : Subgroup (DihedralGroup n)} (hH : H ≤ TauCeti.dihedralRotations n) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup n) H) =
      ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 0 n := by
  have : H.Normal := normal_of_le_rotations hH
  have huniv : Group.permutableSubgroupSet (DihedralGroup n) H = Set.univ := by
    ext K
    simp only [Group.mem_permutableSubgroupSet_iff, Set.mem_univ, iff_true]
    exact Subgroup.ArePermutable.of_normal_left K
  rw [huniv, Nat.card_congr (Equiv.Set.univ (Subgroup (DihedralGroup n))), card_subgroups hn]

/-- Exact permutable-partner count for a non-rotation subgroup `dihedralSubgroup n r i` ($0 < n$,
$r \mid n$):
$$|\mathcal{C}(\mathrm{dihedralSubgroup}\ n\ r\ i)| = \sigma_0(n) +
  \sum_{s \mid n} \frac{\mathrm{lcm}(r, s)}{s} \gcd\!\left(2, \frac{n}{\mathrm{lcm}(r, s)}\right).$$
-/
theorem natCard_permutableSubgroupSet_dihedralSubgroup {n r : ℕ} (hn : 0 < n) (hr : r ∣ n)
    (i : ZMod n) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup n) (dihedralSubgroup n r i)) =
      ArithmeticFunction.sigma 0 n +
        ∑ s ∈ n.divisors, (Nat.lcm r s / s) * Nat.gcd 2 (n / Nat.lcm r s) := by
  change Nat.card {K : Subgroup (DihedralGroup n) //
      Subgroup.ArePermutable (dihedralSubgroup n r i) K} = _
  rw [natCard_subgroups_split hn (fun K ↦ Subgroup.ArePermutable (dihedralSubgroup n r i) K)
    (fun K hK ↦
      let _ : K.Normal := normal_of_le_rotations hK
      Subgroup.ArePermutable.of_normal_right _)]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_dvd : s ∣ n := (Nat.mem_divisors.mp hs).1
  have hb_pos : 0 < n / s := Nat.div_pos (Nat.le_of_dvd hn hs_dvd) (Nat.pos_of_dvd_of_pos hs_dvd hn)
  have hgb : n / Nat.lcm r s ∣ n / s := div_lcm_dvd_div_right hn hr hs_dvd
  have hcast_eq : ∀ j₀ : ZMod (n / s),
      ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hr hs_dvd)) (ZMod (n / Nat.lcm r s))
          (2 * (i - (j₀.val : ZMod n))) =
        2 * (ZMod.castHom (Nat.div_dvd_of_dvd (Nat.lcm_dvd hr hs_dvd)) (ZMod (n / Nat.lcm r s)) i -
          ZMod.castHom hgb (ZMod (n / Nat.lcm r s)) j₀) := by
    intro j₀
    have : NeZero (n / s) := ⟨hb_pos.ne'⟩
    rw [map_mul, map_ofNat, map_sub, map_natCast]
    congr 2
    rw [← map_natCast (ZMod.castHom hgb (ZMod (n / Nat.lcm r s))), ZMod.natCast_zmod_val]
  simp_rw [arePermutable_dihedralSubgroup_iff hn hr hs_dvd, hcast_eq]
  rw [natCard_zmod_two_mul_sub_castHom_eq_zero hb_pos hgb, div_div_div_lcm hn hr hs_dvd]

/-- For every odd natural number $n$ and $i \in \mathbb{Z}/n\mathbb{Z}$, the reflection subgroup
`dihedralSubgroup n 1 i` permutes with exactly $2\sigma_0(n)$ subgroups of `DihedralGroup n`. -/
theorem natCard_permutableSubgroupSet_one_of_odd {n : ℕ} (hn : Odd n) (i : ZMod n) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup n) (dihedralSubgroup n 1 i)) =
      2 * ArithmeticFunction.sigma 0 n := by
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero hn
  rw [natCard_permutableSubgroupSet_dihedralSubgroup hpos (one_dvd n) i]
  have hterm : ∀ s ∈ n.divisors,
      (Nat.lcm 1 s / s) * Nat.gcd 2 (n / Nat.lcm 1 s) = 1 := by
    intro s hs
    have hs_dvd : s ∣ n := (Nat.mem_divisors.mp hs).1
    have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hs_dvd hpos
    have hodd_div : Odd (n / s) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hs_dvd)
    have hcop : Nat.Coprime 2 (n / s) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
      have h0 : (n / s) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      have h1 : (n / s) % 2 = 1 := Nat.odd_iff.mp hodd_div
      omega
    rw [Nat.lcm_one_left, Nat.div_self hs_pos, one_mul, hcop.gcd_eq_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
    ← ArithmeticFunction.sigma_zero_apply, two_mul]

/-- For $n = 2^m n'$ with $n'$ odd and $i \in \mathbb{Z}/n\mathbb{Z}$, the reflection subgroup
`dihedralSubgroup n 1 i` permutes with exactly $\sigma_0(n) + (2m + 1)\sigma_0(n')$ subgroups of
`DihedralGroup n`. -/
theorem natCard_permutableSubgroupSet_one_of_two_pow_mul_odd {n m n' : ℕ}
    (hn : n = 2 ^ m * n') (hn' : Odd n') (i : ZMod n) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup n) (dihedralSubgroup n 1 i)) =
      ArithmeticFunction.sigma 0 n + (2 * m + 1) * ArithmeticFunction.sigma 0 n' := by
  subst hn
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero hn'
  have hpos : 0 < 2 ^ m * n' := by positivity
  rw [natCard_permutableSubgroupSet_dihedralSubgroup hpos (one_dvd _) i,
    sum_two_pow_mul_odd hn' (one_dvd n')]
  congr 2
  have hterm : ∀ s' ∈ n'.divisors, Nat.lcm 1 s' / s' = 1 := fun s' hs' ↦ by
    rw [Nat.lcm_one_left, Nat.div_self (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hs').1 hn'_pos)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
    ← ArithmeticFunction.sigma_zero_apply]

/-- For an odd natural number $n$, a prime divisor $p \mid n$, and $i \in \mathbb{Z}/n\mathbb{Z}$,
the subgroup `dihedralSubgroup n p i` permutes with exactly
$2\sigma_0(n) + (p - 1)\sigma_0(n / p^{v_p(n)})$ subgroups of `DihedralGroup n`. -/
theorem natCard_permutableSubgroupSet_prime_of_odd {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n)
    (hn : Odd n) (i : ZMod n) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup n) (dihedralSubgroup n p i)) =
      2 * ArithmeticFunction.sigma 0 n +
        (p - 1) * ArithmeticFunction.sigma 0 (n / p ^ (n.factorization p)) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero hn
  rw [natCard_permutableSubgroupSet_dihedralSubgroup hpos hpn i]
  have hgcd : ∀ s ∈ n.divisors,
      (Nat.lcm p s / s) * Nat.gcd 2 (n / Nat.lcm p s) = Nat.lcm p s / s := by
    intro s hs
    have hs_dvd : s ∣ n := (Nat.mem_divisors.mp hs).1
    have hlcm_dvd : Nat.lcm p s ∣ n := Nat.lcm_dvd hpn hs_dvd
    have hodd_div : Odd (n / Nat.lcm p s) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hlcm_dvd)
    have hcop : Nat.Coprime 2 (n / Nat.lcm p s) := Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 ↦ by
      have h0 : (n / Nat.lcm p s) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
      have h1 : (n / Nat.lcm p s) % 2 = 1 := Nat.odd_iff.mp hodd_div
      omega
    rw [hcop.gcd_eq_one, mul_one]
  rw [Finset.sum_congr rfl hgcd, sum_lcm_prime_div hp hpos]
  ring

/-- For $n = 2^m n'$ with $n'$ odd, a prime divisor $p \mid n'$, and $i \in \mathbb{Z}/n\mathbb{Z}$,
the subgroup `dihedralSubgroup n p i` permutes with exactly
$\sigma_0(n) + (2m + 1)(\sigma_0(n') + (p - 1)\sigma_0(n' / p^{v_p(n')}))$ subgroups of
`DihedralGroup n`. -/
theorem natCard_permutableSubgroupSet_prime_of_two_pow_mul_odd {n m n' p : ℕ}
    (hn : n = 2 ^ m * n') (hp : p.Prime) (hpn' : p ∣ n') (hn' : Odd n') (i : ZMod n) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup n) (dihedralSubgroup n p i)) =
      ArithmeticFunction.sigma 0 n +
        (2 * m + 1) * (ArithmeticFunction.sigma 0 n' +
          (p - 1) * ArithmeticFunction.sigma 0 (n' / p ^ (n'.factorization p))) := by
  subst hn
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Nat.not_odd_zero hn'
  have hpos : 0 < 2 ^ m * n' := by positivity
  rw [natCard_permutableSubgroupSet_dihedralSubgroup hpos (dvd_mul_of_dvd_right hpn' _) i,
    sum_two_pow_mul_odd hn' hpn', sum_lcm_prime_div hp hn'_pos]

/-- For $j < k$ and $i \in \mathbb{Z}/2^k\mathbb{Z}$, the dihedral subgroup
`dihedralSubgroup (2 ^ k) (2 ^ j) i` permutes with exactly $2^{j+2} + 3k - 2j - 2$ subgroups of
`DihedralGroup (2 ^ k)`. -/
theorem natCard_permutableSubgroupSet_two_pow_of_lt {k j : ℕ} (hj : j < k) (i : ZMod (2 ^ k)) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup (2 ^ k))
        (dihedralSubgroup (2 ^ k) (2 ^ j) i)) =
      2 ^ (j + 2) + 3 * k - 2 * j - 2 := by
  have hpos : 0 < 2 ^ k := by positivity
  have hj_dvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hj.le
  rw [natCard_permutableSubgroupSet_dihedralSubgroup hpos hj_dvd i,
    ArithmeticFunction.sigma_zero_apply, Nat.divisors_prime_pow Nat.prime_two,
    Finset.card_map, Finset.card_range, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ a ∈ Finset.range (k + 1),
      (Nat.lcm (2 ^ j) (2 ^ a) / 2 ^ a) * Nat.gcd 2 (2 ^ k / Nat.lcm (2 ^ j) (2 ^ a)) =
        if a ≤ j then 2 ^ (j - a) * 2 else if a < k then 2 else 1 := by
    intro a ha
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hlcm : Nat.lcm (2 ^ j) (2 ^ a) = 2 ^ max j a := by
      rcases le_total j a with hja | haj
      · rw [Nat.lcm_eq_right (Nat.pow_dvd_pow 2 hja), max_eq_right hja]
      · rw [Nat.lcm_eq_left (Nat.pow_dvd_pow 2 haj), max_eq_left haj]
    rw [hlcm, Nat.pow_div (le_max_right j a) (by decide : 0 < 2),
      Nat.pow_div (max_le hj.le ha_le) (by decide : 0 < 2)]
    by_cases haj : a ≤ j
    · simp only [haj, ↓reduceIte, max_eq_left haj]
      have hkj : 0 < k - j := by omega
      rw [Nat.gcd_eq_left (dvd_pow_self 2 hkj.ne')]
    · simp only [haj, ↓reduceIte, max_eq_right (by omega : j ≤ a), Nat.sub_self, pow_zero, one_mul]
      by_cases hak : a < k
      · simp only [hak, ↓reduceIte]
        have hka : 0 < k - a := by omega
        exact Nat.gcd_eq_left (dvd_pow_self 2 hka.ne')
      · simp only [hak, ↓reduceIte]
        have hka : k - a = 0 := by omega
        rw [hka, pow_zero, Nat.gcd_one_right]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_succ]
  simp only [show ¬ k ≤ j by omega, lt_irrefl k, ↓reduceIte]
  have hsplit : Finset.range k = Finset.range (j + 1) ∪ Finset.Ico (j + 1) k := by
    ext a
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (j + 1)) (Finset.Ico (j + 1) k) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have := Finset.mem_range.mp h1
    have := (Finset.mem_Ico.mp h2).1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsum1 : ∑ a ∈ Finset.range (j + 1),
      (if a ≤ j then 2 ^ (j - a) * 2 else if a < k then 2 else 1) =
      2 ^ (j + 2) - 2 := by
    have h1 : ∀ a ∈ Finset.range (j + 1),
        (if a ≤ j then 2 ^ (j - a) * 2 else if a < k then 2 else 1) = 2 ^ (j - a) * 2 :=
      fun a ha ↦ by simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp ha), ↓reduceIte]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    have hrefl : ∑ a ∈ Finset.range (j + 1), 2 ^ (j - a) = ∑ b ∈ Finset.range (j + 1), 2 ^ b := by
      have h := Finset.sum_range_reflect (fun b ↦ 2 ^ b) (j + 1)
      simpa only [Nat.add_sub_cancel] using h
    rw [hrefl, sum_two_pow_geom j]
    have hpow : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    have hmul : 2 ^ (j + 2) = 2 ^ (j + 1) * 2 := by ring
    omega
  have hsum2 : ∑ a ∈ Finset.Ico (j + 1) k,
      (if a ≤ j then 2 ^ (j - a) * 2 else if a < k then 2 else 1) =
      2 * (k - (j + 1)) := by
    have h2 : ∀ a ∈ Finset.Ico (j + 1) k,
        (if a ≤ j then 2 ^ (j - a) * 2 else if a < k then 2 else 1) = 2 := by
      intro a ha
      have hge : ¬ a ≤ j := by have := (Finset.mem_Ico.mp ha).1; omega
      have hlt : a < k := (Finset.mem_Ico.mp ha).2
      simp only [hge, hlt, ↓reduceIte]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
  rw [hsum1, hsum2]
  have h4 : 4 ≤ 2 ^ (j + 2) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- For $j \le k$ and $i \in \mathbb{Z}/2^k\mathbb{Z}$, exact permutable-partner count of
`dihedralSubgroup (2 ^ k) (2 ^ j) i` inside `DihedralGroup (2 ^ k)`: equal to $2^{k+1} + k$ when
$j = k$ (the whole group `⊤`) and $2^{j+2} + 3k - 2j - 2$ when $j < k$. -/
theorem natCard_permutableSubgroupSet_two_pow {k j : ℕ} (hj : j ≤ k) (i : ZMod (2 ^ k)) :
    Nat.card (Group.permutableSubgroupSet (DihedralGroup (2 ^ k))
        (dihedralSubgroup (2 ^ k) (2 ^ j) i)) =
      if j = k then 2 ^ (k + 1) + k else 2 ^ (j + 2) + 3 * k - 2 * j - 2 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hpos : 0 < 2 ^ j := by positivity
    have hnorm : (dihedralSubgroup (2 ^ j) (2 ^ j) i).Normal :=
      (normal_dihedralSubgroup_iff hpos (dvd_refl _) i).mpr
        (by rw [Nat.div_self hpos]; exact one_dvd 2)
    have huniv : Group.permutableSubgroupSet (DihedralGroup (2 ^ j))
        (dihedralSubgroup (2 ^ j) (2 ^ j) i) = Set.univ := by
      ext K
      simp only [Group.mem_permutableSubgroupSet_iff, Set.mem_univ, iff_true]
      exact Subgroup.ArePermutable.of_normal_left K
    rw [huniv, Nat.card_congr (Equiv.Set.univ (Subgroup (DihedralGroup (2 ^ j)))),
      card_subgroups hpos, ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_zero_apply,
      Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map, Finset.card_map, Finset.card_range]
    simp only [Function.Embedding.coeFn_mk]
    rw [sum_two_pow_geom j]
    have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  · simp only [hjk, ↓reduceIte]
    exact natCard_permutableSubgroupSet_two_pow_of_lt (lt_of_le_of_ne hj hjk) i

end PermutableSubgroupSet

/-! ### 5. Subgroup Commutativity Degree of `DihedralGroup n` -/

section SubgroupCommutativityDegree

/-- Exact number of permutable subgroup pairs in `DihedralGroup n` ($0 < n$):
$$\sigma_0(n)(\sigma_1(n) + \sigma_0(n)) +
  \sum_{r \mid n} \frac{n}{r} \left(\sigma_0(n) +
    \sum_{s \mid n} \frac{\mathrm{lcm}(r, s)}{s} \gcd\!\left(2, \frac{n}{\mathrm{lcm}(r, s)}\right)
  \right).$$ -/
theorem natCard_permutablePairs {n : ℕ} (hn : 0 < n) :
    Nat.card {p : Subgroup (DihedralGroup n) × Subgroup (DihedralGroup n) //
        Subgroup.ArePermutable p.1 p.2} =
      ArithmeticFunction.sigma 0 n *
          (ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 0 n) +
        ∑ r ∈ n.divisors, (n / r) *
          (ArithmeticFunction.sigma 0 n +
            ∑ s ∈ n.divisors, (Nat.lcm r s / s) * Nat.gcd 2 (n / Nat.lcm r s)) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hfinSub : Finite (Subgroup (DihedralGroup n)) :=
    Finite.of_injective (fun H : Subgroup (DihedralGroup n) ↦ (H : Set (DihedralGroup n)))
      SetLike.coe_injective
  let _ : Fintype (Subgroup (DihedralGroup n)) := Fintype.ofFinite _
  let _ : ∀ H : Subgroup (DihedralGroup n),
      Fintype (Group.permutableSubgroupSet (DihedralGroup n) H) := fun _ ↦ Fintype.ofFinite _
  let ePairs : {p : Subgroup (DihedralGroup n) × Subgroup (DihedralGroup n) //
        Subgroup.ArePermutable p.1 p.2} ≃
      Σ H : Subgroup (DihedralGroup n), Group.permutableSubgroupSet (DihedralGroup n) H :=
    ⟨fun ⟨⟨H, K⟩, h⟩ ↦ ⟨H, ⟨K, h⟩⟩, fun ⟨H, ⟨K, h⟩⟩ ↦ ⟨⟨H, K⟩, h⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr ePairs, Nat.card_sigma]
  let R := TauCeti.dihedralRotations n
  let eSplit :
      {H : Subgroup (DihedralGroup n) // H ≤ R} ⊕ {H : Subgroup (DihedralGroup n) // ¬ H ≤ R} ≃
        Subgroup (DihedralGroup n) :=
    Equiv.sumCompl (fun H : Subgroup (DihedralGroup n) ↦ H ≤ R)
  let _ : Fintype {H : Subgroup (DihedralGroup n) // H ≤ R} := Fintype.ofFinite _
  let _ : Fintype {H : Subgroup (DihedralGroup n) // ¬ H ≤ R} := Fintype.ofFinite _
  rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
  congr 1
  · have hrot : ∀ H : {H : Subgroup (DihedralGroup n) // H ≤ R},
        Nat.card (Group.permutableSubgroupSet (DihedralGroup n) (eSplit (Sum.inl H))) =
          ArithmeticFunction.sigma 1 n + ArithmeticFunction.sigma 0 n :=
      fun H ↦ natCard_permutableSubgroupSet_of_le_rotations hn H.property
    rw [Finset.sum_congr rfl fun H _ ↦ hrot H, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    congr 1
    exact natCard_rotationSubgroups hn
  · let eNR := nonRotationSubgroupEquiv hn
    have hfinZ : ∀ d : n.divisors, Fintype (ZMod (n / d.val)) := fun d ↦ by
      have hd : d.val ∣ n := (Nat.mem_divisors.mp d.property).1
      have hpos : 0 < n / d.val := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
      have : NeZero (n / d.val) := ⟨hpos.ne'⟩
      infer_instance
    rw [← Equiv.sum_comp eNR.symm, Fintype.sum_sigma]
    have hfib : ∀ d : n.divisors,
        ∑ i₀ : ZMod (n / d.val),
            Nat.card (Group.permutableSubgroupSet (DihedralGroup n)
              (eSplit (Sum.inr (eNR.symm ⟨d, i₀⟩)))) =
          (n / d.val) * (ArithmeticFunction.sigma 0 n +
            ∑ s ∈ n.divisors, (Nat.lcm d.val s / s) * Nat.gcd 2 (n / Nat.lcm d.val s)) := by
      intro d
      have hd : d.val ∣ n := (Nat.mem_divisors.mp d.property).1
      have hpos : 0 < n / d.val := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
      have : NeZero (n / d.val) := ⟨hpos.ne'⟩
      have hconst : ∀ i₀ : ZMod (n / d.val),
          Nat.card (Group.permutableSubgroupSet (DihedralGroup n)
              (eSplit (Sum.inr (eNR.symm ⟨d, i₀⟩)))) =
            ArithmeticFunction.sigma 0 n +
              ∑ s ∈ n.divisors, (Nat.lcm d.val s / s) * Nat.gcd 2 (n / Nat.lcm d.val s) :=
                  fun i₀ ↦ by
        change Nat.card (Group.permutableSubgroupSet (DihedralGroup n)
            (dihedralSubgroup n d.val (i₀.val : ZMod n))) = _
        exact natCard_permutableSubgroupSet_dihedralSubgroup hn hd _
      rw [Finset.sum_congr rfl fun i₀ _ ↦ hconst i₀, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ZMod.card]
    rw [Finset.sum_congr rfl fun d _ ↦ hfib d, Finset.sum_coe_sort n.divisors (fun r ↦
      (n / r) * (ArithmeticFunction.sigma 0 n +
        ∑ s ∈ n.divisors, (Nat.lcm r s / s) * Nat.gcd 2 (n / Nat.lcm r s)))]

private lemma sum_two_pow_dihedral_aux (k : ℕ) :
    (∑ j ∈ Finset.range k,
        (2 : ℚ) ^ (k - j) * ((2 ^ (j + 2) + 3 * k - 2 * j - 2 : ℕ) : ℚ)) =
      (k : ℚ) * (2 : ℚ) ^ (k + 2) +
        ((3 * (k : ℚ) - 4) * (2 : ℚ) ^ (k + 1) - 2 * (k : ℚ) + 8) := by
  have hterm_q : ∀ j ∈ Finset.range k,
      (2 : ℚ) ^ (k - j) * ((2 ^ (j + 2) + 3 * k - 2 * j - 2 : ℕ) : ℚ) =
        (2 : ℚ) ^ (k + 2) +
          ((k : ℚ) - 2) * (2 : ℚ) ^ (k - j) + 2 * ((k - j : ℕ) : ℚ) * (2 : ℚ) ^ (k - j) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have h4 : 4 ≤ 2 ^ (j + 2) := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsub : ((2 ^ (j + 2) + 3 * k - 2 * j - 2 : ℕ) : ℚ) =
        (2 : ℚ) ^ (j + 2) + 3 * (k : ℚ) - 2 * (j : ℚ) - 2 := by
      have hnat : (2 ^ (j + 2) + 3 * k - 2 * j - 2) + (2 * j + 2) = 2 ^ (j + 2) + 3 * k := by
        omega
      have hq : ((2 ^ (j + 2) + 3 * k - 2 * j - 2 : ℕ) : ℚ) + ((2 * j + 2 : ℕ) : ℚ) =
          ((2 ^ (j + 2) + 3 * k : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq
      linarith
    rw [hsub, Nat.cast_sub hjk.le]
    have hpow_mul : (2 : ℚ) ^ (k - j) * (2 : ℚ) ^ (j + 2) = (2 : ℚ) ^ (k + 2) := by
      rw [← pow_add, show k - j + (j + 2) = k + 2 by omega]
    calc (2 : ℚ) ^ (k - j) * ((2 : ℚ) ^ (j + 2) + 3 * (k : ℚ) - 2 * (j : ℚ) - 2)
        = (2 : ℚ) ^ (k - j) * (2 : ℚ) ^ (j + 2) +
            (2 : ℚ) ^ (k - j) * (3 * (k : ℚ) - 2 * (j : ℚ) - 2) := by ring
      _ = (2 : ℚ) ^ (k + 2) +
            ((k : ℚ) - 2) * (2 : ℚ) ^ (k - j) + 2 * ((k : ℚ) - (j : ℚ)) * (2 : ℚ) ^ (k - j) := by
          rw [hpow_mul]
          ring
  rw [Finset.sum_congr rfl hterm_q, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrefl1 :
      ∑ j ∈ Finset.range k, ((k : ℚ) - 2) * (2 : ℚ) ^ (k - j) =
        ((k : ℚ) - 2) * ((2 : ℚ) ^ (k + 1) - 2) := by
    rw [← Finset.mul_sum]
    congr 1
    have hchg : ∑ j ∈ Finset.range k, (2 : ℚ) ^ (k - j) =
        ∑ m ∈ Finset.range k, (2 : ℚ) ^ (m + 1) := by
      rw [← Finset.sum_range_reflect (fun m ↦ (2 : ℚ) ^ (m + 1)) k]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      congr 1
      omega
    rw [hchg]
    have hnat := sum_two_pow_geom k
    have hq : ((∑ a ∈ Finset.range (k + 1), 2 ^ a : ℕ) : ℚ) = ((2 ^ (k + 1) - 1 : ℕ) : ℚ) :=
      congrArg Nat.cast hnat
    rw [Finset.sum_range_succ'] at hq
    have h1' : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.cast_sub h1'] at hq
    push_cast at hq
    linarith
  have hrefl2 :
      ∑ j ∈ Finset.range k, 2 * ((k - j : ℕ) : ℚ) * (2 : ℚ) ^ (k - j) =
        2 * (((k : ℚ) - 1) * (2 : ℚ) ^ (k + 1) + 2) := by
    have hmul : ∀ j ∈ Finset.range k,
        2 * ((k - j : ℕ) : ℚ) * (2 : ℚ) ^ (k - j) =
          2 * (((k - j : ℕ) : ℚ) * (2 : ℚ) ^ (k - j)) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl hmul, ← Finset.mul_sum]
    congr 1
    rw [← sum_two_pow_weighted k,
      ← Finset.sum_range_reflect (fun m ↦ (m + 1 : ℚ) * (2 : ℚ) ^ (m + 1)) k]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have heq : k - 1 - j + 1 = k - j := by omega
    have hq : ((k - 1 - j : ℕ) : ℚ) + 1 = ((k - j : ℕ) : ℚ) := by
      have h : ((k - 1 - j + 1 : ℕ) : ℚ) = ((k - j : ℕ) : ℚ) := congrArg Nat.cast heq
      simpa only [Nat.cast_add, Nat.cast_one] using h
    rw [heq, hq]
  rw [hrefl1, hrefl2]
  ring

/-- **Subgroup commutativity degree of dihedral $2$-groups**: for every $k \in \mathbb{N}$,
$$sd(D_{2^k}) = \frac{(k - 1) 2^{k+3} + (k + 1) 2^{k+2} + k^2 + 8}{(k + 2^{k+1})^2}.$$ -/
theorem subgroupCommutativityDegree_two_pow (k : ℕ) :
    Group.subgroupCommutativityDegree (DihedralGroup (2 ^ k)) =
      ((k - 1 : ℚ) * 2 ^ (k + 3) + (k + 1 : ℚ) * 2 ^ (k + 2) + (k : ℚ) ^ 2 + 8) /
        ((k : ℚ) + 2 ^ (k + 1)) ^ 2 := by
  have hpos : 0 < 2 ^ k := by positivity
  have : NeZero (2 ^ k) := ⟨hpos.ne'⟩
  have hσ0 : ArithmeticFunction.sigma 0 (2 ^ k) = k + 1 := by
    rw [ArithmeticFunction.sigma_zero_apply, Nat.divisors_prime_pow Nat.prime_two,
      Finset.card_map, Finset.card_range]
  have hσ1 : ArithmeticFunction.sigma 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    exact sum_two_pow_geom k
  have hcard : Nat.card (Subgroup (DihedralGroup (2 ^ k))) = k + 2 ^ (k + 1) := by
    rw [card_subgroups hpos, hσ0, hσ1]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  rw [Group.subgroupCommutativityDegree_def, hcard, natCard_permutablePairs hpos]
  have hden : ((k + 2 ^ (k + 1) : ℕ) : ℚ) ^ 2 = ((k : ℚ) + 2 ^ (k + 1)) ^ 2 := by push_cast; rfl
  rw [hden]
  congr 1
  have hinner : ∀ j ∈ Finset.range (k + 1),
      ArithmeticFunction.sigma 0 (2 ^ k) +
          ∑ s ∈ (2 ^ k).divisors,
            (Nat.lcm (2 ^ j) s / s) * Nat.gcd 2 (2 ^ k / Nat.lcm (2 ^ j) s) =
        if j = k then 2 ^ (k + 1) + k else 2 ^ (j + 2) + 3 * k - 2 * j - 2 := by
    intro j hj
    have hle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← natCard_permutableSubgroupSet_dihedralSubgroup hpos (Nat.pow_dvd_pow 2 hle)
        (0 : ZMod (2 ^ k)), natCard_permutableSubgroupSet_two_pow hle]
  have hsum_div :
      ∑ r ∈ (2 ^ k).divisors, (2 ^ k / r) *
          (ArithmeticFunction.sigma 0 (2 ^ k) +
            ∑ s ∈ (2 ^ k).divisors,
              (Nat.lcm r s / s) * Nat.gcd 2 (2 ^ k / Nat.lcm r s)) =
        (2 ^ (k + 1) + k) +
          ∑ j ∈ Finset.range k, 2 ^ (k - j) * (2 ^ (j + 2) + 3 * k - 2 * j - 2) := by
    have hmap :
        ∑ r ∈ (2 ^ k).divisors, (2 ^ k / r) *
            (ArithmeticFunction.sigma 0 (2 ^ k) +
              ∑ s ∈ (2 ^ k).divisors,
                (Nat.lcm r s / s) * Nat.gcd 2 (2 ^ k / Nat.lcm r s)) =
          ∑ j ∈ Finset.range (k + 1), (2 ^ k / 2 ^ j) *
            (ArithmeticFunction.sigma 0 (2 ^ k) +
              ∑ s ∈ (2 ^ k).divisors,
                (Nat.lcm (2 ^ j) s / s) * Nat.gcd 2 (2 ^ k / Nat.lcm (2 ^ j) s)) := by
      let f : ℕ → ℕ := fun r ↦ (2 ^ k / r) *
        (ArithmeticFunction.sigma 0 (2 ^ k) +
          ∑ s ∈ (2 ^ k).divisors, (Nat.lcm r s / s) * Nat.gcd 2 (2 ^ k / Nat.lcm r s))
      change ∑ r ∈ (2 ^ k).divisors, f r = ∑ j ∈ Finset.range (k + 1), f (2 ^ j)
      rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
      rfl
    rw [hmap]
    have hcongr : ∀ j ∈ Finset.range (k + 1),
        (2 ^ k / 2 ^ j) *
            (ArithmeticFunction.sigma 0 (2 ^ k) +
              ∑ s ∈ (2 ^ k).divisors,
                (Nat.lcm (2 ^ j) s / s) * Nat.gcd 2 (2 ^ k / Nat.lcm (2 ^ j) s)) =
          2 ^ (k - j) * (if j = k then 2 ^ (k + 1) + k else 2 ^ (j + 2) + 3 * k - 2 * j - 2) := by
      intro j hj
      rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) (by decide : 0 < 2),
        hinner j hj]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    simp only [↓reduceIte]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by simp only [(Finset.mem_range.mp hj).ne, ↓reduceIte]
  rw [hsum_div, hσ0, hσ1]
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hσ_sum : 2 ^ (k + 1) - 1 + (k + 1) = 2 ^ (k + 1) + k := by omega
  rw [hσ_sum]
  push_cast
  rw [sum_two_pow_dihedral_aux k]
  have hpow3 : (2 : ℚ) ^ (k + 3) = 4 * (2 : ℚ) ^ (k + 1) := by
    rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
    ring
  have hpow2 : (2 : ℚ) ^ (k + 2) = 2 * (2 : ℚ) ^ (k + 1) := by
    rw [show k + 2 = (k + 1) + 1 by omega, pow_add]
    ring
  rw [hpow3, hpow2]
  ring

/-- Concrete evaluation: `DihedralGroup 3` ($S_3$, order $6$) has subgroup commutativity degree
$5 / 6$. -/
theorem subgroupCommutativityDegree_three :
    Group.subgroupCommutativityDegree (DihedralGroup 3) = 5 / 6 := by
  rw [Group.subgroupCommutativityDegree_def, natCard_permutablePairs (by decide),
    card_subgroups_three]
  have hnum : ArithmeticFunction.sigma 0 3 *
      (ArithmeticFunction.sigma 1 3 + ArithmeticFunction.sigma 0 3) +
      ∑ r ∈ (3 : ℕ).divisors, (3 / r) *
        (ArithmeticFunction.sigma 0 3 +
          ∑ s ∈ (3 : ℕ).divisors, (Nat.lcm r s / s) * Nat.gcd 2 (3 / Nat.lcm r s)) = 30 := by
    decide
  rw [hnum]
  norm_num

/-- Concrete evaluation: `DihedralGroup 4` (order $8$) has subgroup commutativity degree
$23 / 25$. -/
theorem subgroupCommutativityDegree_four :
    Group.subgroupCommutativityDegree (DihedralGroup 4) = 23 / 25 := by
  have h := subgroupCommutativityDegree_two_pow 2
  norm_num at h
  exact h

/-- Concrete evaluation: `DihedralGroup 6` (order $12$) has subgroup commutativity degree
$101 / 128$. -/
theorem subgroupCommutativityDegree_six :
    Group.subgroupCommutativityDegree (DihedralGroup 6) = 101 / 128 := by
  rw [Group.subgroupCommutativityDegree_def, natCard_permutablePairs (by decide),
    card_subgroups (by decide)]
  have hnum : ArithmeticFunction.sigma 0 6 *
      (ArithmeticFunction.sigma 1 6 + ArithmeticFunction.sigma 0 6) +
      ∑ r ∈ (6 : ℕ).divisors, (6 / r) *
        (ArithmeticFunction.sigma 0 6 +
          ∑ s ∈ (6 : ℕ).divisors, (Nat.lcm r s / s) * Nat.gcd 2 (6 / Nat.lcm r s)) = 202 := by
    decide
  have hden : ArithmeticFunction.sigma 1 6 + ArithmeticFunction.sigma 0 6 = 16 := by decide
  rw [hnum, hden]
  norm_num

end SubgroupCommutativityDegree

end DihedralGroup

end
