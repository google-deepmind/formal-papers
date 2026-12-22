module

public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.FieldTheory.Finite.Minpoly.Orbit
public import TauCeti.Algebra.GroupWithZero.Basic

/-!
# Cyclotomic Cosets Modulo $n$, Orbit Partitions, and Group-Ring Coset Sums

For a nonzero modulus $n \in \mathbb{N}$ (`[NeZero n]`), a multiplier $l \in \mathbb{N}$, and
$\gamma \in \mathbb{Z}/n\mathbb{Z}$, this module defines the $l$-cyclotomic coset
$C_{l, n}(\gamma) = \{\gamma (l \bmod n)^k \mid k \in \mathbb{N}\} \subseteq
\mathbb{Z}/n\mathbb{Z}$, the divisor-level scaling embedding $\sigma_{d, m} :
\mathbb{Z}/m\mathbb{Z} \hookrightarrow \mathbb{Z}/(dm)\mathbb{Z}$, and subset/coset sums in the
cyclic quotient algebra $R[X]/\langle X^n - 1 \rangle$, establishing:

1. **Universal coset membership and scaling**: pigeonhole periodicity identifies
   `ZMod.cyclotomicCoset n l γ` with $\{\gamma (l \bmod n)^k \mid k \in \mathbb{N}\}$ without any
   coprimality hypothesis on $l$, together with scaling by arbitrary elements and units.
2. **Orbit partition under coprimality**: when `l.Coprime n`, `ZMod.cyclotomicCoset n l γ` is the
   orbit of $\gamma$ under $\langle u_l \rangle \le (\mathbb{Z}/n\mathbb{Z})^\times$, yielding
   equal-or-disjoint partitioning, inverse stability, cardinality divisibility into
   $\mathrm{ord}_{\mathbb{Z}/n\mathbb{Z}}(l)$, and unit-coset size $\mathrm{ord}(l \bmod n)$.
3. **Divisor-level scaling**: for nonzero $d, m$, `ZMod.mulScale d m` maps $C_{l, m}(\gamma_0)$
   injectively onto $C_{l, dm}(\sigma_{d, m}(\gamma_0))$.
4. **Frobenius orbit and minimal polynomial bridge**: over a finite field $F$ of cardinality $q$
   and an algebraic extension $E/F$ with a primitive $n$-th root of unity $\alpha \in E$,
   $(\mathrm{minpoly}_F(\alpha^{\widetilde{\gamma}}))$ mapped to $E[X]$ equals
   $\prod_{i \in C_{q, n}(\gamma)} (X - \alpha^{\widetilde{i}})$ of degree $|C_{q, n}(\gamma)|$.
5. **Cyclic quotient algebra and coset-equivariant double counting**: over any commutative ring $R$,
   multiplying subset sums in $R[X]/\langle X^n - 1 \rangle$ is governed by additive fiber counts
   $m_{A, B}(c) = |(c - B) \cap A|$; when `l.Coprime n`, $A = C_{l, n}(\gamma_1)$,
   $P = C_{l, n}(\gamma_2)$, and $B$ is $l$-invariant, $m_{A, B}$ is constant on $P$ and satisfies
   $|P| \cdot m_{A, B}(c_0) = |A| \cdot |(a_0 + B) \cap P|$.

## Main declarations

- `ZMod.cyclotomicCoset`, `ZMod.mem_cyclotomicCoset`, `ZMod.cyclotomicCoset_eq_image_range_orderOf`,
  `ZMod.coe_cyclotomicCoset_eq_orbit_zpowers`, `ZMod.cyclotomicCoset_eq_or_disjoint`:
  $l$-cyclotomic cosets modulo $n$ and their orbit-partition structure.
- `ZMod.mulScale`, `ZMod.mulScaleAddHom`, `ZMod.cyclotomicCoset_mulScale`,
  `ZMod.card_cyclotomicCoset_mulScale_of_isUnit`: divisor-level scaling embeddings and coset
  transport.
- `ZMod.orbit_pow_val_eq_image_cyclotomicCoset`, `ZMod.toFinset_finite_orbit_pow_val`,
  `ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset`,
  `ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset`: Frobenius orbit and minimal polynomial
  bridge over finite fields.
- `ZMod.subsetPoly`, `ZMod.cosetPoly`, `ZMod.subsetQuot`, `ZMod.cosetQuot`,
  `ZMod.mk_X_pow_val_mul`, `ZMod.subsetQuot_mul_eq_sum_filter`,
  `ZMod.subsetQuot_mul_eq_sum_vadd_neg_inter`, `ZMod.subsetQuot_mul_eq_sum_partition`:
  cyclic quotient ring subset/coset sums and partition multiplication formulas.
- `ZMod.card_filter_add_eq_const_on_cyclotomicCoset`,
  `ZMod.card_vadd_inter_cyclotomicCoset_const`,
  `ZMod.card_cyclotomicCoset_mul_card_filter_add_eq`, `ZMod.cosetQuot_mul_eq_sum_partition`:
  coset-equivariant constancy and double-counting identities.

## References

* Ronald Orozco López, *Schur ring and Codes for $S$-subgroups over $\Z_{2}^{n}$*,
  arXiv:1906.04250 (2019) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Pointwise Polynomial

namespace ZMod

section CyclotomicCosetDefs

/-- The **$l$-cyclotomic coset** of $\gamma \in \mathbb{Z}/n\mathbb{Z}$ modulo $n$, defined as
$\{\gamma (l \bmod n)^k \mid 0 \le k < n\}$. For nonzero $n \ge 1$, the pigeonhole principle shows
that this finite set coincides with $\{\gamma (l \bmod n)^k \mid k \in \mathbb{N}\}$ for all $l$. -/
def cyclotomicCoset (n : ℕ) (l : ℕ) (γ : ZMod n) : Finset (ZMod n) :=
  (Finset.range n).image (fun k ↦ γ * (l : ZMod n) ^ k)

/-- Definitional unfolding of `ZMod.cyclotomicCoset`. -/
lemma cyclotomicCoset_def (n : ℕ) (l : ℕ) (γ : ZMod n) :
    cyclotomicCoset n l γ = (Finset.range n).image (fun k ↦ γ * (l : ZMod n) ^ k) := by rfl

/-- Universal membership characterization for `ZMod.cyclotomicCoset`: $x \in C_{l, n}(\gamma)$ if
and only if $x = \gamma (l \bmod n)^k$ for some $k \in \mathbb{N}$. -/
theorem mem_cyclotomicCoset {n : ℕ} [NeZero n] {l : ℕ} {γ x : ZMod n} :
    x ∈ cyclotomicCoset n l γ ↔ ∃ k : ℕ, x = γ * (l : ZMod n) ^ k := by
  rw [cyclotomicCoset_def, Finset.mem_image]
  refine ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  subst hk
  have hlt : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
    rw [ZMod.card, Fintype.card_fin]; exact Nat.lt_succ_self n
  obtain ⟨a, b, hab, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (n + 1) ↦ γ * (l : ZMod n) ^ i.val) hlt
  have hpair : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ γ * (l : ZMod n) ^ i = γ * (l : ZMod n) ^ j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact ⟨a.val, b.val, h, Nat.lt_succ_iff.mp b.isLt, heq⟩
    · exact ⟨b.val, a.val, h, Nat.lt_succ_iff.mp a.isLt, heq.symm⟩
  rcases hpair with ⟨i, j, hij, hjn, hpow⟩
  suffices ∀ m : ℕ, ∃ k' < j, γ * (l : ZMod n) ^ k' = γ * (l : ZMod n) ^ m by
    obtain ⟨k', hk'j, hk'⟩ := this k
    exact ⟨k', Finset.mem_range.mpr (lt_of_lt_of_le hk'j hjn), hk'⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hmj : m < j
    · exact ⟨m, hmj, rfl⟩
    · have hle : j ≤ m := not_lt.mp hmj
      obtain ⟨k', hk'j, hk'⟩ := ih (i + (m - j)) (by omega)
      refine ⟨k', hk'j, hk'.trans ?_⟩
      rw [pow_add, ← mul_assoc, hpow, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

/-- Every residue $\gamma \in \mathbb{Z}/n\mathbb{Z}$ belongs to its own $l$-cyclotomic coset. -/
theorem self_mem_cyclotomicCoset (n : ℕ) [NeZero n] (l : ℕ) (γ : ZMod n) :
    γ ∈ cyclotomicCoset n l γ := mem_cyclotomicCoset.mpr ⟨0, by simp⟩

/-- Every $l$-cyclotomic coset is nonempty. -/
theorem cyclotomicCoset_nonempty (n : ℕ) [NeZero n] (l : ℕ) (γ : ZMod n) :
    (cyclotomicCoset n l γ).Nonempty := ⟨γ, self_mem_cyclotomicCoset n l γ⟩

/-- The $l$-cyclotomic coset of $0$ is $\{0\}$. -/
@[simp, grind =]
theorem cyclotomicCoset_zero (n : ℕ) [NeZero n] (l : ℕ) : cyclotomicCoset n l 0 = {0} := by
  ext x; simp [mem_cyclotomicCoset]

/-- Closure of `ZMod.cyclotomicCoset n l γ` under multiplication by $(l \bmod n)^k$. -/
theorem mul_pow_mem_cyclotomicCoset {n : ℕ} [NeZero n] {l : ℕ} {γ x : ZMod n}
    (hx : x ∈ cyclotomicCoset n l γ) (k : ℕ) :
    x * (l : ZMod n) ^ k ∈ cyclotomicCoset n l γ := by
  rcases mem_cyclotomicCoset.mp hx with ⟨m, rfl⟩
  exact mem_cyclotomicCoset.mpr ⟨m + k, by rw [mul_assoc, ← pow_add]⟩

/-- Closure of `ZMod.cyclotomicCoset n l γ` under right multiplication by $(l \bmod n)$. -/
theorem mul_mem_cyclotomicCoset {n : ℕ} [NeZero n] {l : ℕ} {γ x : ZMod n}
    (hx : x ∈ cyclotomicCoset n l γ) : x * (l : ZMod n) ∈ cyclotomicCoset n l γ := by
  simpa using mul_pow_mem_cyclotomicCoset hx 1

/-- Closure of `ZMod.cyclotomicCoset n l γ` under left multiplication by $(l \bmod n)$. -/
theorem natCast_mul_mem_cyclotomicCoset {n : ℕ} [NeZero n] {l : ℕ} {γ x : ZMod n}
    (hx : x ∈ cyclotomicCoset n l γ) : (l : ZMod n) * x ∈ cyclotomicCoset n l γ := by
  rw [mul_comm]; exact mul_mem_cyclotomicCoset hx

/-- If $\gamma_1 \in C_{l, n}(\gamma_2)$, then $C_{l, n}(\gamma_1) \subseteq C_{l, n}(\gamma_2)$. -/
theorem cyclotomicCoset_subset_of_mem {n : ℕ} [NeZero n] {l : ℕ} {γ₁ γ₂ : ZMod n}
    (h : γ₁ ∈ cyclotomicCoset n l γ₂) : cyclotomicCoset n l γ₁ ⊆ cyclotomicCoset n l γ₂ :=
  fun _ hx ↦ by
    rcases mem_cyclotomicCoset.mp hx with ⟨k, rfl⟩; exact mul_pow_mem_cyclotomicCoset h k

/-- Scaling a cyclotomic coset by any $c \in \mathbb{Z}/n\mathbb{Z}$ satisfies
$C_{l, n}(c \gamma) = c \cdot C_{l, n}(\gamma)$. -/
theorem cyclotomicCoset_mul_left (n : ℕ) [NeZero n] (l : ℕ) (c γ : ZMod n) :
    cyclotomicCoset n l (c * γ) = (cyclotomicCoset n l γ).image (c * ·) := by
  ext x; simp only [mem_cyclotomicCoset, Finset.mem_image]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨γ * (l : ZMod n) ^ k, ⟨k, rfl⟩, by rw [hk, mul_assoc]⟩, ?_⟩
  rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (mul_assoc c γ _).symm⟩

/-- Negating a cyclotomic coset satisfies $C_{l, n}(-\gamma) = -C_{l, n}(\gamma)$. -/
theorem cyclotomicCoset_neg (n : ℕ) [NeZero n] (l : ℕ) (γ : ZMod n) :
    cyclotomicCoset n l (-γ) = (cyclotomicCoset n l γ).image (-·) := by
  simpa using cyclotomicCoset_mul_left n l (-1) γ

/-- Multiplying the generator by a unit $c \in (\mathbb{Z}/n\mathbb{Z})^\times$ preserves the
cardinality of `ZMod.cyclotomicCoset`. -/
theorem card_cyclotomicCoset_mul_of_isUnit {n : ℕ} [NeZero n] {l : ℕ} {c : ZMod n}
    (hc : IsUnit c) (γ : ZMod n) :
    #(cyclotomicCoset n l (c * γ)) = #(cyclotomicCoset n l γ) := by
  rw [cyclotomicCoset_mul_left]
  exact Finset.card_image_of_injective _ hc.mul_right_injective

/-- Negation preserves the cardinality of `ZMod.cyclotomicCoset`. -/
theorem card_cyclotomicCoset_neg (n : ℕ) [NeZero n] (l : ℕ) (γ : ZMod n) :
    #(cyclotomicCoset n l (-γ)) = #(cyclotomicCoset n l γ) := by
  rw [cyclotomicCoset_neg]; exact Finset.card_image_of_injective _ neg_injective

end CyclotomicCosetDefs

section CyclotomicCosetOrbit

private lemma orderOf_pos_of_coprime {n l : ℕ} (hcop : l.Coprime n) :
    0 < orderOf (l : ZMod n) := by
  rw [← ZMod.coe_unitOfCoprime l hcop, orderOf_units]
  exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime l hcop)).orderOf_pos

/-- When $\gcd(l, n) = 1$, `ZMod.cyclotomicCoset n l γ` is the image of
$\{0, \dots, \mathrm{ord}_{\mathbb{Z}/n\mathbb{Z}}(l) - 1\}$ under $k \mapsto \gamma l^k$. -/
theorem cyclotomicCoset_eq_image_range_orderOf {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (γ : ZMod n) :
    cyclotomicCoset n l γ =
      (Finset.range (orderOf (l : ZMod n))).image (fun k ↦ γ * (l : ZMod n) ^ k) := by
  ext x; rw [mem_cyclotomicCoset, Finset.mem_image]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k % orderOf (l : ZMod n),
    Finset.mem_range.mpr (Nat.mod_lt k (orderOf_pos_of_coprime hcop)), by
      rw [hk, pow_mod_orderOf]⟩,
    fun ⟨k, _, hk⟩ ↦ ⟨k, hk.symm⟩⟩

/-- When $\gcd(l, n) = 1$, the underlying set of `ZMod.cyclotomicCoset n l γ` equals the orbit of
$\gamma$ under the cyclic subgroup $\langle u_l \rangle \le (\mathbb{Z}/n\mathbb{Z})^\times$. -/
theorem coe_cyclotomicCoset_eq_orbit_zpowers {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (γ : ZMod n) :
    (cyclotomicCoset n l γ : Set (ZMod n)) =
      MulAction.orbit (Subgroup.zpowers (ZMod.unitOfCoprime l hcop)) γ := by
  set u := ZMod.unitOfCoprime l hcop
  have hord : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
  have hu_val : (u : ZMod n) = (l : ZMod n) := ZMod.coe_unitOfCoprime l hcop
  ext x; rw [Finset.mem_coe, mem_cyclotomicCoset, MulAction.mem_orbit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    refine ⟨⟨u ^ k, Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), zpow_natCast u k⟩⟩, ?_⟩
    change ((u ^ k : (ZMod n)ˣ) : ZMod n) * γ = γ * (l : ZMod n) ^ k
    rw [Units.val_pow_eq_pow_val, hu_val, mul_comm]
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hm_pos : (0 : ℤ) < (orderOf u : ℤ) := by exact_mod_cast hord
    let r : ℕ := (m % (orderOf u : ℤ)).toNat
    have hg_pow : g = u ^ r := by
      rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg m hm_pos.ne'),
        zpow_mod_orderOf]
    refine ⟨r, ?_⟩
    change (g : ZMod n) * γ = γ * (l : ZMod n) ^ r
    rw [hg_pow, Units.val_pow_eq_pow_val, hu_val, mul_comm]

/-- When $\gcd(l, n) = 1$, $|C_{l, n}(1)| = \mathrm{ord}_{\mathbb{Z}/n\mathbb{Z}}(l)$. -/
theorem card_cyclotomicCoset_one {n l : ℕ} [NeZero n] (hcop : l.Coprime n) :
    #(cyclotomicCoset n l 1) = orderOf (l : ZMod n) := by
  rw [cyclotomicCoset_eq_image_range_orderOf hcop 1]
  have hinj : Set.InjOn (fun k : ℕ ↦ (1 : ZMod n) * (l : ZMod n) ^ k)
      ↑(Finset.range (orderOf (l : ZMod n))) := fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_range, one_mul] at ha hb hab
    exact (pow_injOn_Iio_orderOf ha hb) hab
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- When $\gcd(l, n) = 1$ and $\gamma \in (\mathbb{Z}/n\mathbb{Z})^\times$,
$|C_{l, n}(\gamma)| = \mathrm{ord}_{\mathbb{Z}/n\mathbb{Z}}(l)$. -/
theorem card_cyclotomicCoset_of_isUnit {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    {γ : ZMod n} (hγ : IsUnit γ) :
    #(cyclotomicCoset n l γ) = orderOf (l : ZMod n) := by
  rw [← mul_one γ, card_cyclotomicCoset_mul_of_isUnit hγ 1, card_cyclotomicCoset_one hcop]

/-- When $\gcd(l, n) = 1$, $|C_{l, n}(\gamma)| \mid \mathrm{ord}_{\mathbb{Z}/n\mathbb{Z}}(l)$ for
every $\gamma \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem card_cyclotomicCoset_dvd_orderOf {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (γ : ZMod n) :
    #(cyclotomicCoset n l γ) ∣ orderOf (l : ZMod n) := by
  classical
  set H := Subgroup.zpowers (ZMod.unitOfCoprime l hcop)
  have hcard_orb : #(cyclotomicCoset n l γ) = Nat.card (MulAction.orbit H γ) := by
    rw [← coe_cyclotomicCoset_eq_orbit_zpowers hcop γ, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hcard_H : Nat.card H = orderOf (l : ZMod n) := by
    rw [Nat.card_zpowers, ← orderOf_units, ZMod.coe_unitOfCoprime l hcop]
  rw [hcard_orb, ← hcard_H, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer H γ)]
  exact Subgroup.index_dvd_card (MulAction.stabilizer H γ)

/-- When $\gcd(l, n) = 1$, `ZMod.cyclotomicCoset n l γ` is closed under multiplication by
$(l \bmod n)^{-1}$. -/
theorem inv_mul_mem_cyclotomicCoset {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    {γ x : ZMod n} (hx : x ∈ cyclotomicCoset n l γ) :
    (l : ZMod n)⁻¹ * x ∈ cyclotomicCoset n l γ := by
  have hu : IsUnit (l : ZMod n) := (isUnit_iff_coprime l n).mpr hcop
  have hinv : (l : ZMod n)⁻¹ = (l : ZMod n) ^ (orderOf (l : ZMod n) - 1) := by
    have hmul : (l : ZMod n) * (l : ZMod n) ^ (orderOf (l : ZMod n) - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos_of_coprime hcop), pow_orderOf_eq_one]
    calc (l : ZMod n)⁻¹
        = (l : ZMod n)⁻¹ * ((l : ZMod n) * (l : ZMod n) ^ (orderOf (l : ZMod n) - 1)) := by
          rw [hmul, mul_one]
      _ = (l : ZMod n) ^ (orderOf (l : ZMod n) - 1) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]
  rw [hinv, mul_comm]; exact mul_pow_mem_cyclotomicCoset hx (orderOf (l : ZMod n) - 1)

/-- When $\gcd(l, n) = 1$, multiplication by $(l \bmod n)$ maps `ZMod.cyclotomicCoset n l γ`
bijectively onto itself. -/
theorem image_mul_cyclotomicCoset {n l : ℕ} [NeZero n] (hcop : l.Coprime n) (γ : ZMod n) :
    (cyclotomicCoset n l γ).image (fun x ↦ (l : ZMod n) * x) = cyclotomicCoset n l γ := by
  have hu : IsUnit (l : ZMod n) := (isUnit_iff_coprime l n).mpr hcop
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [Finset.card_image_of_injective _ hu.mul_right_injective])
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  exact natCast_mul_mem_cyclotomicCoset hx

/-- When $\gcd(l, n) = 1$, $\gamma_1 \in C_{l, n}(\gamma_2)$ implies
$C_{l, n}(\gamma_1) = C_{l, n}(\gamma_2)$. -/
theorem cyclotomicCoset_eq_of_mem {n l : ℕ} [NeZero n] (hcop : l.Coprime n) {γ₁ γ₂ : ZMod n}
    (h : γ₁ ∈ cyclotomicCoset n l γ₂) :
    cyclotomicCoset n l γ₁ = cyclotomicCoset n l γ₂ := by
  rw [← Finset.coe_inj, coe_cyclotomicCoset_eq_orbit_zpowers hcop γ₁,
    coe_cyclotomicCoset_eq_orbit_zpowers hcop γ₂]
  exact MulAction.orbit_eq_iff.mpr ((coe_cyclotomicCoset_eq_orbit_zpowers hcop γ₂) ▸ h)

/-- When $\gcd(l, n) = 1$, coset membership is symmetric:
$\gamma_1 \in C_{l, n}(\gamma_2) \iff \gamma_2 \in C_{l, n}(\gamma_1)$. -/
theorem mem_cyclotomicCoset_comm {n l : ℕ} [NeZero n] (hcop : l.Coprime n) {γ₁ γ₂ : ZMod n} :
    γ₁ ∈ cyclotomicCoset n l γ₂ ↔ γ₂ ∈ cyclotomicCoset n l γ₁ :=
  ⟨fun h ↦ cyclotomicCoset_eq_of_mem hcop h ▸ self_mem_cyclotomicCoset n l γ₂,
   fun h ↦ cyclotomicCoset_eq_of_mem hcop h ▸ self_mem_cyclotomicCoset n l γ₁⟩

/-- When $\gcd(l, n) = 1$, $C_{l, n}(\gamma_1) = C_{l, n}(\gamma_2)$ if and only if
$\gamma_1 \in C_{l, n}(\gamma_2)$. -/
theorem cyclotomicCoset_eq_iff_mem {n l : ℕ} [NeZero n] (hcop : l.Coprime n) {γ₁ γ₂ : ZMod n} :
    cyclotomicCoset n l γ₁ = cyclotomicCoset n l γ₂ ↔ γ₁ ∈ cyclotomicCoset n l γ₂ :=
  ⟨fun h ↦ h ▸ self_mem_cyclotomicCoset n l γ₁, cyclotomicCoset_eq_of_mem hcop⟩

/-- When $\gcd(l, n) = 1$, any two $l$-cyclotomic cosets modulo $n$ are either equal or disjoint. -/
theorem cyclotomicCoset_eq_or_disjoint {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (γ₁ γ₂ : ZMod n) :
    cyclotomicCoset n l γ₁ = cyclotomicCoset n l γ₂ ∨
      Disjoint (cyclotomicCoset n l γ₁) (cyclotomicCoset n l γ₂) := by
  by_cases h : Disjoint (cyclotomicCoset n l γ₁) (cyclotomicCoset n l γ₂)
  · exact Or.inr h
  · left
    rcases Finset.not_disjoint_iff.mp h with ⟨x, hx₁, hx₂⟩
    exact (cyclotomicCoset_eq_of_mem hcop hx₁).symm.trans (cyclotomicCoset_eq_of_mem hcop hx₂)

end CyclotomicCosetOrbit

section DivisorScale

/-- The **divisor-level scaling map** $\sigma_{d, m} : \mathbb{Z}/m\mathbb{Z} \to
\mathbb{Z}/(dm)\mathbb{Z}$ sending $x$ to $d\,\widetilde{x} \bmod (dm)$. -/
def mulScale (d m : ℕ) (x : ZMod m) : ZMod (d * m) := ((d * x.val : ℕ) : ZMod (d * m))

/-- Definitional unfolding of `ZMod.mulScale`. -/
lemma mulScale_def (d m : ℕ) (x : ZMod m) :
    mulScale d m x = ((d * x.val : ℕ) : ZMod (d * m)) := by rfl

/-- `ZMod.mulScale d m` sends $0$ to $0$. -/
@[simp, grind =]
theorem mulScale_zero (d m : ℕ) : mulScale d m 0 = 0 := by
  rw [mulScale_def, val_zero, mul_zero, Nat.cast_zero]

/-- For nonzero $d, m \in \mathbb{N}$, $\widetilde{\sigma_{d, m}(x)} = d\,\widetilde{x}$. -/
theorem val_mulScale {d m : ℕ} [NeZero d] [NeZero m] (x : ZMod m) :
    (mulScale d m x).val = d * x.val := by
  rw [mulScale_def, val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt (NeZero.pos d))]

/-- For nonzero $d, m \in \mathbb{N}$, `ZMod.mulScale d m` is injective. -/
theorem mulScale_injective {d m : ℕ} [NeZero d] [NeZero m] :
    Function.Injective (mulScale d m) := fun _ _ h ↦
  val_injective _ (Nat.eq_of_mul_eq_mul_left (NeZero.pos d)
    ((val_mulScale _).symm.trans ((congr_arg ZMod.val h).trans (val_mulScale _))))

/-- For nonzero $m \in \mathbb{N}$, `ZMod.mulScale d m` is additive. -/
theorem mulScale_add {d m : ℕ} [NeZero m] (x y : ZMod m) :
    mulScale d m (x + y) = mulScale d m x + mulScale d m y := by
  rw [mulScale_def, mulScale_def, mulScale_def, val_add, ← Nat.cast_add, ← mul_add]
  have hmod : d * (x.val + y.val) =
      d * ((x.val + y.val) % m) + (d * m) * ((x.val + y.val) / m) := by
    conv_lhs => rw [← Nat.mod_add_div (x.val + y.val) m]
    rw [mul_add, mul_assoc]
  rw [hmod, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _), add_zero]

/-- For all $d, m \in \mathbb{N}$, `ZMod.mulScale d m` is $\mathbb{N}$-equivariant:
$\sigma_{d, m}(x \cdot (k \bmod m)) = \sigma_{d, m}(x) \cdot (k \bmod dm)$. -/
theorem mulScale_mul_natCast {d m : ℕ} (x : ZMod m) (k : ℕ) :
    mulScale d m (x * (k : ZMod m)) = mulScale d m x * (k : ZMod (d * m)) := by
  rw [mulScale_def, mulScale_def, ← Nat.cast_mul, val_mul, val_natCast, Nat.mul_mod_mod]
  have hmod : d * x.val * k = d * ((x.val * k) % m) + (d * m) * ((x.val * k) / m) := by
    calc d * x.val * k = d * ((x.val * k) % m + m * ((x.val * k) / m)) := by
          rw [mul_assoc, Nat.mod_add_div]
      _ = d * ((x.val * k) % m) + (d * m) * ((x.val * k) / m) := by rw [mul_add, mul_assoc]
  rw [hmod, Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_right _ _), add_zero]

/-- Bundled additive monoid homomorphism $\sigma_{d, m} : \mathbb{Z}/m\mathbb{Z} \to+
\mathbb{Z}/(dm)\mathbb{Z}$ for nonzero $m \in \mathbb{N}$. -/
def mulScaleAddHom (d m : ℕ) [NeZero m] : ZMod m →+ ZMod (d * m) where
  toFun := mulScale d m
  map_zero' := mulScale_zero d m
  map_add' := mulScale_add

/-- Evaluation of `ZMod.mulScaleAddHom` agrees with `ZMod.mulScale`. -/
@[simp, grind =]
lemma mulScaleAddHom_apply (d m : ℕ) [NeZero m] (x : ZMod m) :
    mulScaleAddHom d m x = mulScale d m x := by rfl

/-- Divisor-level scaling maps $C_{l, m}(\gamma_0)$ onto $C_{l, dm}(\sigma_{d, m}(\gamma_0))$. -/
theorem cyclotomicCoset_mulScale {d m : ℕ} [NeZero d] [NeZero m] (l : ℕ) (γ₀ : ZMod m) :
    cyclotomicCoset (d * m) l (mulScale d m γ₀) =
      (cyclotomicCoset m l γ₀).image (mulScale d m) := by
  have hpow : ∀ k : ℕ, mulScale d m (γ₀ * (l : ZMod m) ^ k) =
      mulScale d m γ₀ * (l : ZMod (d * m)) ^ k := fun k ↦ by
    rw [← Nat.cast_pow, mulScale_mul_natCast, Nat.cast_pow]
  ext z; simp only [mem_cyclotomicCoset, Finset.mem_image]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨γ₀ * (l : ZMod m) ^ k, ⟨k, rfl⟩, (hpow k).trans hk.symm⟩, ?_⟩
  rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, hpow k⟩

/-- Divisor-level scaling preserves cyclotomic coset cardinality:
$|C_{l, dm}(\sigma_{d, m}(\gamma_0))| = |C_{l, m}(\gamma_0)|$. -/
theorem card_cyclotomicCoset_mulScale {d m : ℕ} [NeZero d] [NeZero m] (l : ℕ) (γ₀ : ZMod m) :
    #(cyclotomicCoset (d * m) l (mulScale d m γ₀)) = #(cyclotomicCoset m l γ₀) := by
  rw [cyclotomicCoset_mulScale, Finset.card_image_of_injective _ mulScale_injective]

/-- Explicit range description of a divisor-scaled coset when $\gcd(l, m) = 1$:
$C_{l, dm}(\sigma_{d, m}(\gamma_0))$ is the image of
$\{0, \dots, \mathrm{ord}_{\mathbb{Z}/m\mathbb{Z}}(l) - 1\}$ under
$k \mapsto \sigma_{d, m}(\gamma_0) (l \bmod dm)^k$. -/
theorem cyclotomicCoset_mulScale_eq_image_range_orderOf {d m l : ℕ} [NeZero d] [NeZero m]
    (hcop : l.Coprime m) (γ₀ : ZMod m) :
    cyclotomicCoset (d * m) l (mulScale d m γ₀) =
      (Finset.range (orderOf (l : ZMod m))).image
        (fun k ↦ mulScale d m γ₀ * (l : ZMod (d * m)) ^ k) := by
  rw [cyclotomicCoset_mulScale, cyclotomicCoset_eq_image_range_orderOf hcop γ₀, Finset.image_image]
  refine Finset.image_congr fun k _ ↦ ?_
  change mulScale d m (γ₀ * (l : ZMod m) ^ k) = mulScale d m γ₀ * (l : ZMod (d * m)) ^ k
  rw [← Nat.cast_pow, mulScale_mul_natCast, Nat.cast_pow]

/-- When $\gcd(l, m) = 1$ and $\gamma_0 \in (\mathbb{Z}/m\mathbb{Z})^\times$,
$|C_{l, dm}(\sigma_{d, m}(\gamma_0))| = \mathrm{ord}_{\mathbb{Z}/m\mathbb{Z}}(l)$. -/
theorem card_cyclotomicCoset_mulScale_of_isUnit {d m l : ℕ} [NeZero d] [NeZero m]
    (hcop : l.Coprime m) {γ₀ : ZMod m} (hγ₀ : IsUnit γ₀) :
    #(cyclotomicCoset (d * m) l (mulScale d m γ₀)) = orderOf (l : ZMod m) := by
  rw [card_cyclotomicCoset_mulScale, card_cyclotomicCoset_of_isUnit hcop hγ₀]

end DivisorScale

section FrobeniusMinpolyBridge

/-- For a primitive $n$-th root of unity $\alpha$ in a commutative monoid ($n \ge 1$), the exponent
map $i \mapsto \alpha^{\widetilde{i}}$ from $\mathbb{Z}/n\mathbb{Z}$ is injective. -/
theorem pow_val_injective {M : Type*} [CommMonoid M] {n : ℕ} [NeZero n] {α : M}
    (hα : IsPrimitiveRoot α n) :
    Function.Injective (fun i : ZMod n ↦ α ^ i.val) := fun i j h ↦
  val_injective _ (hα.pow_inj i.val_lt j.val_lt h)

private lemma pow_val_pow_card_pow {M : Type*} [CommMonoid M] {n : ℕ} {α : M}
    (hα : IsPrimitiveRoot α n) (q : ℕ) (γ : ZMod n) (k : ℕ) :
    (α ^ γ.val) ^ (q ^ k) = α ^ (γ * (q : ZMod n) ^ k).val := by
  rw [← pow_mul, val_mul, ← Nat.cast_pow, val_natCast, Nat.mul_mod_mod]
  conv_lhs => rw [← Nat.mod_add_div (γ.val * q ^ k) n]
  rw [pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one]

/-- Over a finite field $F$ and algebraic extension $E/F$ containing a primitive $n$-th root of
unity $\alpha \in E$, the $F$-Frobenius orbit of $\alpha^{\widetilde{\gamma}}$ equals the image of
$C_{|F|, n}(\gamma)$ under $i \mapsto \alpha^{\widetilde{i}}$. -/
theorem orbit_pow_val_eq_image_cyclotomicCoset (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (γ : ZMod n) :
    MulAction.orbit (Subgroup.zpowers (FiniteField.frobeniusAlgEquivOfAlgebraic F E)) (α ^ γ.val) =
      (fun i : ZMod n ↦ α ^ i.val) '' (cyclotomicCoset n (Fintype.card F) γ : Set (ZMod n)) := by
  ext β; rw [TauCeti.FiniteField.mem_orbit_iff_exists_pow_card_pow, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨γ * (Fintype.card F : ZMod n) ^ k, Finset.mem_coe.mpr (mem_cyclotomicCoset.mpr ⟨k, rfl⟩),
      (pow_val_pow_card_pow hα (Fintype.card F) γ k).symm⟩
  · rintro ⟨i, hi, rfl⟩
    rcases mem_cyclotomicCoset.mp (Finset.mem_coe.mp hi) with ⟨k, rfl⟩
    exact ⟨k, pow_val_pow_card_pow hα (Fintype.card F) γ k⟩

/-- Finset form of `ZMod.orbit_pow_val_eq_image_cyclotomicCoset`: the finite $F$-Frobenius orbit
of $\alpha^{\widetilde{\gamma}}$ equals
`(cyclotomicCoset n (Fintype.card F) γ).image (fun i ↦ α ^ i.val)`. -/
theorem toFinset_finite_orbit_pow_val (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [DecidableEq E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (γ : ZMod n) :
    (TauCeti.FiniteField.finite_orbit F (α ^ γ.val)).toFinset =
      (cyclotomicCoset n (Fintype.card F) γ).image (fun i ↦ α ^ i.val) := by
  ext β; rw [Set.Finite.mem_toFinset, orbit_pow_val_eq_image_cyclotomicCoset F hα γ]; simp

/-- **Minimal polynomial factorization over a cyclotomic coset**: for a finite field $F$, an
algebraic extension $E/F$, and a primitive $n$-th root of unity $\alpha \in E$,
$(\mathrm{minpoly}_F(\alpha^{\widetilde{\gamma}}))$ mapped to $E[X]$ equals
$\prod_{i \in C_{|F|, n}(\gamma)} (X - \alpha^{\widetilde{i}})$. -/
theorem map_minpoly_pow_val_eq_prod_cyclotomicCoset (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (γ : ZMod n) :
    (minpoly F (α ^ γ.val)).map (algebraMap F E) =
      ∏ i ∈ cyclotomicCoset n (Fintype.card F) γ, (Polynomial.X - Polynomial.C (α ^ i.val)) := by
  classical
  rw [TauCeti.FiniteField.map_minpoly_eq_prod_orbit F (α ^ γ.val),
    toFinset_finite_orbit_pow_val F hα γ,
    Finset.prod_image (fun _ _ _ _ h ↦ pow_val_injective hα h)]

/-- **Minimal polynomial degree equals cyclotomic coset cardinality**: for a finite field $F$, an
algebraic extension $E/F$, and a primitive $n$-th root of unity $\alpha \in E$,
$\deg(\mathrm{minpoly}_F(\alpha^{\widetilde{\gamma}})) = |C_{|F|, n}(\gamma)|$. -/
theorem natDegree_minpoly_pow_val_eq_card_cyclotomicCoset (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (γ : ZMod n) :
    (minpoly F (α ^ γ.val)).natDegree = #(cyclotomicCoset n (Fintype.card F) γ) := by
  classical
  rw [← TauCeti.FiniteField.natCard_orbit_eq_natDegree_minpoly F (α ^ γ.val),
    Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (TauCeti.FiniteField.finite_orbit F (α ^ γ.val)),
    toFinset_finite_orbit_pow_val F hα γ,
    Finset.card_image_of_injective _ (pow_val_injective hα)]

/-- Two powers $\alpha^{\widetilde{\gamma_1}}, \alpha^{\widetilde{\gamma_2}}$ of a primitive
$n$-th root of unity over a finite field $F$ have the same minimal polynomial over $F$ if and only
if $\gamma_1 \in C_{|F|, n}(\gamma_2)$. -/
theorem minpoly_pow_val_eq_iff_mem_cyclotomicCoset (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    {n : ℕ} [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) {γ₁ γ₂ : ZMod n} :
    minpoly F (α ^ γ₁.val) = minpoly F (α ^ γ₂.val) ↔
      γ₁ ∈ cyclotomicCoset n (Fintype.card F) γ₂ := by
  rw [← TauCeti.FiniteField.mem_orbit_iff_minpoly_eq,
    orbit_pow_val_eq_image_cyclotomicCoset F hα γ₂, Set.mem_image]
  exact ⟨fun ⟨i, hi, heq⟩ ↦ pow_val_injective hα heq ▸ hi, fun h ↦ ⟨γ₁, h, rfl⟩⟩

end FrobeniusMinpolyBridge

section CyclicQuotientSubsetSums

/-- The **subset polynomial** $f_S(X) = \sum_{i \in S} X^{\widetilde{i}} \in R[X]$ attached to a
finite subset $S \subseteq \mathbb{Z}/n\mathbb{Z}$ over a semiring $R$. -/
noncomputable def subsetPoly (R : Type*) [Semiring R] {n : ℕ} (S : Finset (ZMod n)) : R[X] :=
  ∑ i ∈ S, Polynomial.X ^ i.val

/-- Definitional unfolding of `ZMod.subsetPoly`. -/
lemma subsetPoly_def (R : Type*) [Semiring R] {n : ℕ} (S : Finset (ZMod n)) :
    subsetPoly R S = ∑ i ∈ S, Polynomial.X ^ i.val := by rfl

/-- The subset polynomial of the empty set is $0$. -/
@[simp, grind =]
theorem subsetPoly_empty (R : Type*) [Semiring R] (n : ℕ) :
    subsetPoly R (∅ : Finset (ZMod n)) = 0 := by rw [subsetPoly_def, Finset.sum_empty]

/-- The subset polynomial of a singleton $\{a\}$ is $X^{\widetilde{a}}$. -/
@[simp, grind =]
theorem subsetPoly_singleton (R : Type*) [Semiring R] {n : ℕ} (a : ZMod n) :
    subsetPoly R ({a} : Finset (ZMod n)) = Polynomial.X ^ a.val := by
  rw [subsetPoly_def, Finset.sum_singleton]

/-- The subset polynomial of $\{0\}$ is $1$. -/
theorem subsetPoly_singleton_zero (R : Type*) [Semiring R] (n : ℕ) :
    subsetPoly R ({0} : Finset (ZMod n)) = 1 := by
  rw [subsetPoly_singleton, val_zero, pow_zero]

/-- Additivity of `ZMod.subsetPoly` on disjoint unions. -/
theorem subsetPoly_union {R : Type*} [Semiring R] {n : ℕ} {S T : Finset (ZMod n)}
    (h : Disjoint S T) : subsetPoly R (S ∪ T) = subsetPoly R S + subsetPoly R T := by
  rw [subsetPoly_def, subsetPoly_def, subsetPoly_def, Finset.sum_union h]

/-- `ZMod.subsetPoly` commutes with polynomial map induced by a semiring homomorphism. -/
theorem map_subsetPoly {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {n : ℕ}
    (A : Finset (ZMod n)) : (subsetPoly R A).map φ = subsetPoly S A := by
  simp [subsetPoly_def, Polynomial.map_sum]

/-- The **coset polynomial** $f_{C_{l, n}(\gamma)}(X) = \sum_{i \in C_{l, n}(\gamma)}
X^{\widetilde{i}} \in R[X]$. -/
noncomputable def cosetPoly (R : Type*) [Semiring R] (n : ℕ) (l : ℕ) (γ : ZMod n) :
    R[X] := subsetPoly R (cyclotomicCoset n l γ)

/-- Definitional unfolding of `ZMod.cosetPoly`. -/
lemma cosetPoly_def (R : Type*) [Semiring R] (n : ℕ) (l : ℕ) (γ : ZMod n) :
    cosetPoly R n l γ = subsetPoly R (cyclotomicCoset n l γ) := by rfl

/-- The coset polynomial of $0$ is $1$. -/
@[simp, grind =]
theorem cosetPoly_zero (R : Type*) [Semiring R] (n : ℕ) [NeZero n] (l : ℕ) :
    cosetPoly R n l 0 = 1 := by
  rw [cosetPoly_def, cyclotomicCoset_zero, subsetPoly_singleton_zero]

/-- The **cyclic group-ring subset sum** $\overline{f}_S \in R[X]/\langle X^n - 1 \rangle$, the
canonical quotient image of `ZMod.subsetPoly R S`. -/
noncomputable def subsetQuot (R : Type*) [CommRing R] {n : ℕ} (S : Finset (ZMod n)) :
    R[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]) :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) (subsetPoly R S)

/-- Definitional unfolding of `ZMod.subsetQuot`. -/
lemma subsetQuot_def (R : Type*) [CommRing R] {n : ℕ} (S : Finset (ZMod n)) :
    subsetQuot R S =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) (subsetPoly R S) := by rfl

/-- Expansion of `ZMod.subsetQuot R S` as a sum of quotient monomials
$\overline{X}^{\widetilde{i}}$. -/
theorem subsetQuot_eq_sum (R : Type*) [CommRing R] {n : ℕ} (S : Finset (ZMod n)) :
    subsetQuot R S =
      ∑ i ∈ S, Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
        (Polynomial.X ^ i.val) := by rw [subsetQuot_def, subsetPoly_def, map_sum]

/-- The cyclic quotient subset sum of the empty set is $0$. -/
@[simp, grind =]
theorem subsetQuot_empty (R : Type*) [CommRing R] (n : ℕ) :
    subsetQuot R (∅ : Finset (ZMod n)) = 0 := by rw [subsetQuot_def, subsetPoly_empty, map_zero]

/-- The cyclic quotient subset sum of a singleton $\{a\}$ is $\overline{X}^{\widetilde{a}}$. -/
@[simp, grind =]
theorem subsetQuot_singleton (R : Type*) [CommRing R] {n : ℕ} (a : ZMod n) :
    subsetQuot R ({a} : Finset (ZMod n)) =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
        (Polynomial.X ^ a.val) := by rw [subsetQuot_def, subsetPoly_singleton]

/-- The cyclic quotient subset sum of $\{0\}$ is $1$. -/
theorem subsetQuot_singleton_zero (R : Type*) [CommRing R] (n : ℕ) :
    subsetQuot R ({0} : Finset (ZMod n)) = 1 := by
  rw [subsetQuot_def, subsetPoly_singleton_zero, map_one]

/-- Additivity of `ZMod.subsetQuot` on disjoint unions. -/
theorem subsetQuot_union {R : Type*} [CommRing R] {n : ℕ} {S T : Finset (ZMod n)}
    (h : Disjoint S T) : subsetQuot R (S ∪ T) = subsetQuot R S + subsetQuot R T := by
  rw [subsetQuot_def, subsetQuot_def, subsetQuot_def, subsetPoly_union h, map_add]

/-- Additivity of `ZMod.subsetQuot` on pairwise-disjoint indexed unions. -/
theorem subsetQuot_biUnion {R ι : Type*} [CommRing R] {n : ℕ} {s : Finset ι}
    {P : ι → Finset (ZMod n)} (h : (s : Set ι).PairwiseDisjoint P) :
    subsetQuot R (s.biUnion P) = ∑ k ∈ s, subsetQuot R (P k) := by
  rw [subsetQuot_eq_sum, Finset.sum_biUnion h]
  exact Finset.sum_congr rfl fun k _ ↦ (subsetQuot_eq_sum R (P k)).symm

/-- The **cyclic group-ring coset sum** $\overline{f}_{C_{l, n}(\gamma)} \in
R[X]/\langle X^n - 1 \rangle$. -/
noncomputable def cosetQuot (R : Type*) [CommRing R] (n : ℕ) (l : ℕ) (γ : ZMod n) :
    R[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]) :=
  subsetQuot R (cyclotomicCoset n l γ)

/-- Definitional unfolding of `ZMod.cosetQuot`. -/
lemma cosetQuot_def (R : Type*) [CommRing R] (n : ℕ) (l : ℕ) (γ : ZMod n) :
    cosetQuot R n l γ = subsetQuot R (cyclotomicCoset n l γ) := by rfl

/-- The cyclic group-ring coset sum of $0$ is $1$. -/
@[simp, grind =]
theorem cosetQuot_zero (R : Type*) [CommRing R] (n : ℕ) [NeZero n] (l : ℕ) :
    cosetQuot R n l 0 = 1 := by
  rw [cosetQuot_def, cyclotomicCoset_zero, subsetQuot_singleton_zero]

/-- In $R[X]/\langle X^n - 1 \rangle$, $\overline{X}^n = 1$. -/
theorem mk_X_pow_self_eq_one (R : Type*) [CommRing R] (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) (Polynomial.X ^ n) = 1 := by
  rw [← map_one (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))),
    Ideal.Quotient.eq]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- In $R[X]/\langle X^n - 1 \rangle$, $\overline{X}^k = \overline{X}^{k \bmod n}$ for
all $k \in \mathbb{N}$. -/
theorem mk_X_pow_mod (R : Type*) [CommRing R] {n : ℕ} (k : ℕ) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) (Polynomial.X ^ k) =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
        (Polynomial.X ^ (k % n)) := by
  conv_lhs => rw [← Nat.mod_add_div k n]
  rw [pow_add, map_mul, pow_mul,
    map_pow (Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))) (Polynomial.X ^ n),
    mk_X_pow_self_eq_one, one_pow, mul_one]

/-- In $R[X]/\langle X^n - 1 \rangle$ ($n \ge 1$),
$\overline{X}^{\widetilde{a}} \cdot \overline{X}^{\widetilde{b}} =
\overline{X}^{\widetilde{a + b}}$ for all $a, b \in \mathbb{Z}/n\mathbb{Z}$. -/
theorem mk_X_pow_val_mul (R : Type*) [CommRing R] {n : ℕ} [NeZero n] (a b : ZMod n) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) (Polynomial.X ^ a.val) *
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) (Polynomial.X ^ b.val) =
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
        (Polynomial.X ^ (a + b).val) := by
  rw [← map_mul, ← pow_add, mk_X_pow_mod, val_add]

/-- Additive convolution fiber counts equal translated negated intersections:
$|\{(a, b) \in A \times B \mid a + b = c\}| = |(c + (-B)) \cap A|$. -/
theorem card_filter_add_eq_card_vadd_neg_inter {n : ℕ} (A B : Finset (ZMod n)) (c : ZMod n) :
    #((A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c)) = #((c +ᵥ B.image (-·)) ∩ A) := by
  refine Finset.card_bij (fun ab _ ↦ ab.1) ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    rw [Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image]
    exact ⟨⟨-b, Finset.mem_image_of_mem _ hab.1.2, by rw [vadd_eq_add, ← hab.2]; ring⟩, hab.1.1⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
    simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
    dsimp only at ha; subst ha
    exact Prod.ext rfl (add_left_cancel (h₁.2.trans h₂.2.symm))
  · intro a ha
    rw [Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image] at ha
    rcases ha with ⟨⟨y, hy, hay⟩, haA⟩
    rcases Finset.mem_image.mp hy with ⟨b, hbB, rfl⟩
    rw [vadd_eq_add] at hay
    exact ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨haA, hbB⟩, by rw [← hay]; ring⟩, rfl⟩

/-- **Fiber-count product formula in $R[X]/\langle X^n - 1 \rangle$**:
$\overline{f}_A \cdot \overline{f}_B = \sum_{c \in \mathbb{Z}/n\mathbb{Z}}
|\{(a, b) \in A \times B \mid a + b = c\}| \cdot \overline{X}^{\widetilde{c}}$. -/
theorem subsetQuot_mul_eq_sum_filter (R : Type*) [CommRing R] {n : ℕ} [NeZero n]
    (A B : Finset (ZMod n)) :
    subsetQuot R A * subsetQuot R B =
      ∑ c : ZMod n,
        (#((A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c)) :
          R[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) *
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
            (Polynomial.X ^ c.val) := by
  let π := Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
  change subsetQuot R A * subsetQuot R B =
    ∑ c : ZMod n, (#((A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c)) : _) * π (Polynomial.X ^ c.val)
  rw [subsetQuot_eq_sum, subsetQuot_eq_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmul : ∑ ab ∈ A ×ˢ B, π (Polynomial.X ^ ab.1.val) * π (Polynomial.X ^ ab.2.val) =
      ∑ ab ∈ A ×ˢ B, π (Polynomial.X ^ (ab.1 + ab.2).val) :=
    Finset.sum_congr rfl fun ab _ ↦ mk_X_pow_val_mul R ab.1 ab.2
  rw [hmul, ← Finset.sum_fiberwise_of_maps_to (g := fun ab : ZMod n × ZMod n ↦ ab.1 + ab.2)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcongr : ∑ ab ∈ (A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c),
      π (Polynomial.X ^ (ab.1 + ab.2).val) =
      ∑ _ab ∈ (A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c), π (Polynomial.X ^ c.val) :=
    Finset.sum_congr rfl fun ab hab ↦ by rw [(Finset.mem_filter.mp hab).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-- **Translation-intersection product formula in $R[X]/\langle X^n - 1 \rangle$**:
$\overline{f}_A \cdot \overline{f}_B = \sum_{c \in \mathbb{Z}/n\mathbb{Z}}
|(c + (-B)) \cap A| \cdot \overline{X}^{\widetilde{c}}$. -/
theorem subsetQuot_mul_eq_sum_vadd_neg_inter (R : Type*) [CommRing R] {n : ℕ} [NeZero n]
    (A B : Finset (ZMod n)) :
    subsetQuot R A * subsetQuot R B =
      ∑ c : ZMod n,
        (#((c +ᵥ B.image (-·)) ∩ A) :
          R[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) *
          Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ n - 1} : Set R[X]))
            (Polynomial.X ^ c.val) := by
  rw [subsetQuot_mul_eq_sum_filter]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [card_filter_add_eq_card_vadd_neg_inter]

/-- **Partition product formula in $R[X]/\langle X^n - 1 \rangle$**: if $\{P_k\}_{k \in s}$
partitions $\mathbb{Z}/n\mathbb{Z}$ and the fiber multiplicity
$|\{(a, b) \in A \times B \mid a + b = c\}|$ takes the constant value $\mu(k)$ on each cell $P_k$,
then $\overline{f}_A \cdot \overline{f}_B = \sum_{k \in s} \mu(k)\,\overline{f}_{P_k}$. -/
theorem subsetQuot_mul_eq_sum_partition (R : Type*) [CommRing R] {n : ℕ} [NeZero n]
    {ι : Type*} {s : Finset ι} {P : ι → Finset (ZMod n)}
    (hdisj : (s : Set ι).PairwiseDisjoint P) (hcover : s.biUnion P = Finset.univ)
    (A B : Finset (ZMod n)) (μ : ι → ℕ)
    (hconst : ∀ k ∈ s, ∀ c ∈ P k, #((A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c)) = μ k) :
    subsetQuot R A * subsetQuot R B =
      ∑ k ∈ s,
        (μ k : R[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) * subsetQuot R (P k) := by
  rw [subsetQuot_mul_eq_sum_filter, ← hcover, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [subsetQuot_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [hconst k hk c hc]

end CyclicQuotientSubsetSums

section CosetEquivariantDoubleCounting

private lemma image_mul_pow_eq_self_of_invariant {n l : ℕ} (hcop : l.Coprime n)
    {B : Finset (ZMod n)} (hB : ∀ b ∈ B, (l : ZMod n) * b ∈ B) (k : ℕ) :
    B.image (fun b ↦ b * (l : ZMod n) ^ k) = B := by
  have hu : IsUnit (l : ZMod n) := (isUnit_iff_coprime l n).mpr hcop
  have h1 : ∀ b ∈ B, b * (l : ZMod n) ^ k ∈ B := by
    induction k with
    | zero => intro b hb; simpa using hb
    | succ k ih =>
      intro b hb; rw [pow_succ, ← mul_assoc, mul_comm _ (l : ZMod n)]; exact hB _ (ih b hb)
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [Finset.card_image_of_injective _ (hu.pow k).mul_left_injective])
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩; exact h1 b hb

private lemma mem_of_mul_pow_mem_of_invariant {n l : ℕ} (hcop : l.Coprime n)
    {B : Finset (ZMod n)} (hB : ∀ b ∈ B, (l : ZMod n) * b ∈ B) (k : ℕ) {b : ZMod n} :
    b * (l : ZMod n) ^ k ∈ B ↔ b ∈ B := by
  have hu : IsUnit (l : ZMod n) := (isUnit_iff_coprime l n).mpr hcop
  have himg := image_mul_pow_eq_self_of_invariant hcop hB k
  refine ⟨fun h ↦ ?_, fun h ↦ himg ▸ Finset.mem_image_of_mem _ h⟩
  rw [← himg, Finset.mem_image] at h
  rcases h with ⟨b', hb', hbb'⟩
  exact (hu.pow k).mul_left_injective hbb' ▸ hb'

/-- **Constancy of additive fiber counts along a cyclotomic coset**: when $\gcd(l, n) = 1$,
$A = C_{l, n}(\gamma_1)$, $P = C_{l, n}(\gamma_2)$, and $B \subseteq \mathbb{Z}/n\mathbb{Z}$ is
$l$-invariant, $|\{(a, b) \in A \times B \mid a + b = c\}|$ is independent of $c \in P$. -/
theorem card_filter_add_eq_const_on_cyclotomicCoset {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (γ₁ γ₂ : ZMod n) {B : Finset (ZMod n)} (hB : ∀ b ∈ B, (l : ZMod n) * b ∈ B)
    {c₁ c₂ : ZMod n} (hc₁ : c₁ ∈ cyclotomicCoset n l γ₂) (hc₂ : c₂ ∈ cyclotomicCoset n l γ₂) :
    #(((cyclotomicCoset n l γ₁) ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c₁)) =
      #(((cyclotomicCoset n l γ₁) ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c₂)) := by
  rcases mem_cyclotomicCoset.mp ((cyclotomicCoset_eq_of_mem hcop hc₁).symm ▸ hc₂) with ⟨k, rfl⟩
  have hu : IsUnit ((l : ZMod n) ^ k) := ((isUnit_iff_coprime l n).mpr hcop).pow k
  have hA : ∀ a ∈ cyclotomicCoset n l γ₁, (l : ZMod n) * a ∈ cyclotomicCoset n l γ₁ :=
    fun _ ha ↦ natCast_mul_mem_cyclotomicCoset ha
  refine Finset.card_bij (fun ab _ ↦ (ab.1 * (l : ZMod n) ^ k, ab.2 * (l : ZMod n) ^ k)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab ⊢
    exact ⟨⟨mul_pow_mem_cyclotomicCoset hab.1.1 k,
      (mem_of_mul_pow_mem_of_invariant hcop hB k).mpr hab.1.2⟩, by rw [← add_mul, hab.2]⟩
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hu.mul_left_injective h.1) (hu.mul_left_injective h.2)
  · intro ⟨a', b'⟩ hab'
    simp only [Finset.mem_filter, Finset.mem_product] at hab'
    have ha_img : a' ∈ (cyclotomicCoset n l γ₁).image (fun a ↦ a * (l : ZMod n) ^ k) := by
      rw [image_mul_pow_eq_self_of_invariant hcop hA k]; exact hab'.1.1
    have hb_img : b' ∈ B.image (fun b ↦ b * (l : ZMod n) ^ k) := by
      rw [image_mul_pow_eq_self_of_invariant hcop hB k]; exact hab'.1.2
    rcases Finset.mem_image.mp ha_img with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hb_img with ⟨b, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩,
      hu.mul_left_injective (show (a + b) * (l : ZMod n) ^ k = c₁ * (l : ZMod n) ^ k by
        rw [add_mul, hab'.2])⟩, rfl⟩

/-- **Constancy of translated intersections along a cyclotomic coset**: when $\gcd(l, n) = 1$,
$A = C_{l, n}(\gamma_1)$, $P = C_{l, n}(\gamma_2)$, and $B \subseteq \mathbb{Z}/n\mathbb{Z}$ is
$l$-invariant, $|(a + B) \cap P|$ is independent of $a \in A$. -/
theorem card_vadd_inter_cyclotomicCoset_const {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (γ₁ γ₂ : ZMod n) {B : Finset (ZMod n)} (hB : ∀ b ∈ B, (l : ZMod n) * b ∈ B)
    {a₁ a₂ : ZMod n} (ha₁ : a₁ ∈ cyclotomicCoset n l γ₁) (ha₂ : a₂ ∈ cyclotomicCoset n l γ₁) :
    #((a₁ +ᵥ B) ∩ cyclotomicCoset n l γ₂) = #((a₂ +ᵥ B) ∩ cyclotomicCoset n l γ₂) := by
  rcases mem_cyclotomicCoset.mp ((cyclotomicCoset_eq_of_mem hcop ha₁).symm ▸ ha₂) with ⟨k, rfl⟩
  have hu : IsUnit ((l : ZMod n) ^ k) := ((isUnit_iff_coprime l n).mpr hcop).pow k
  have hP : ∀ p ∈ cyclotomicCoset n l γ₂, (l : ZMod n) * p ∈ cyclotomicCoset n l γ₂ :=
    fun _ hp ↦ natCast_mul_mem_cyclotomicCoset hp
  refine Finset.card_bij (fun x _ ↦ x * (l : ZMod n) ^ k) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image] at hx ⊢
    rcases hx with ⟨⟨b, hb, rfl⟩, hxP⟩
    rw [vadd_eq_add] at hxP ⊢
    exact ⟨⟨b * (l : ZMod n) ^ k, (mem_of_mul_pow_mem_of_invariant hcop hB k).mpr hb, by
      rw [vadd_eq_add, add_mul]⟩, mul_pow_mem_cyclotomicCoset hxP k⟩
  · intro _ _ _ _ h; exact hu.mul_left_injective h
  · intro y hy
    rw [Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image] at hy
    rcases hy with ⟨⟨b', hb', hyb'⟩, hyP⟩
    rw [vadd_eq_add] at hyb'
    have hb_img : b' ∈ B.image (fun b ↦ b * (l : ZMod n) ^ k) := by
      rw [image_mul_pow_eq_self_of_invariant hcop hB k]; exact hb'
    rcases Finset.mem_image.mp hb_img with ⟨b, hb, rfl⟩
    refine ⟨a₁ + b, Finset.mem_inter.mpr ⟨Finset.mem_vadd_finset.mpr ⟨b, hb, rfl⟩,
      ?_⟩, by rw [add_mul, hyb']⟩
    rw [← mem_of_mul_pow_mem_of_invariant hcop hP k, add_mul, hyb']; exact hyP

/-- **Coset-equivariant double-counting identity**: when $\gcd(l, n) = 1$, $A = C_{l, n}(\gamma_1)$,
$P = C_{l, n}(\gamma_2)$, and $B \subseteq \mathbb{Z}/n\mathbb{Z}$ is $l$-invariant, then for any
$a_0 \in A$ and $c_0 \in P$,
$|P| \cdot |\{(a, b) \in A \times B \mid a + b = c_0\}| = |A| \cdot |(a_0 + B) \cap P|$. -/
theorem card_cyclotomicCoset_mul_card_filter_add_eq {n l : ℕ} [NeZero n] (hcop : l.Coprime n)
    (γ₁ γ₂ : ZMod n) {B : Finset (ZMod n)} (hB : ∀ b ∈ B, (l : ZMod n) * b ∈ B)
    {a₀ c₀ : ZMod n} (ha₀ : a₀ ∈ cyclotomicCoset n l γ₁) (hc₀ : c₀ ∈ cyclotomicCoset n l γ₂) :
    #(cyclotomicCoset n l γ₂) *
      #(((cyclotomicCoset n l γ₁) ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c₀)) =
      #(cyclotomicCoset n l γ₁) * #((a₀ +ᵥ B) ∩ cyclotomicCoset n l γ₂) := by
  let A := cyclotomicCoset n l γ₁
  let P := cyclotomicCoset n l γ₂
  let W := (A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 ∈ P)
  have hW_P : #W = #P * #((A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c₀)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun ab : ZMod n × ZMod n ↦ ab.1 + ab.2) (s := W)
      (t := P) (fun ab hab ↦ (Finset.mem_filter.mp hab).2)]
    have hcongr : ∑ c ∈ P, #(W.filter (fun ab ↦ ab.1 + ab.2 = c)) =
        ∑ _c ∈ P, #((A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c₀)) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hfilt : W.filter (fun ab ↦ ab.1 + ab.2 = c) =
          (A ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = c) := by
        ext ab; simp only [W, Finset.mem_filter]
        exact ⟨fun ⟨⟨hab, _⟩, heq⟩ ↦ ⟨hab, heq⟩, fun ⟨hab, heq⟩ ↦ ⟨⟨hab, heq.symm ▸ hc⟩, heq⟩⟩
      rw [hfilt]; exact card_filter_add_eq_const_on_cyclotomicCoset hcop γ₁ γ₂ hB hc hc₀
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  have hW_A : #W = #A * #((a₀ +ᵥ B) ∩ P) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := W) (t := A)
      (fun ab hab ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1)]
    have hcongr : ∑ a ∈ A, #(W.filter (fun ab ↦ ab.1 = a)) = ∑ _a ∈ A, #((a₀ +ᵥ B) ∩ P) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hfib : #(W.filter (fun ab ↦ ab.1 = a)) = #((a +ᵥ B) ∩ P) := by
        refine Finset.card_bij (fun ab _ ↦ a + ab.2) ?_ ?_ ?_
        · intro ⟨a', b⟩ hab
          simp only [W, Finset.mem_filter, Finset.mem_product] at hab
          rcases hab with ⟨⟨⟨_, hbB⟩, hmem⟩, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_vadd_finset.mpr ⟨b, hbB, rfl⟩, hmem⟩
        · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
          simp only [Finset.mem_filter] at h₁ h₂
          exact Prod.ext (h₁.2.trans h₂.2.symm) (add_left_cancel heq)
        · intro x hx
          rw [Finset.mem_inter, Finset.vadd_finset_def, Finset.mem_image] at hx
          rcases hx with ⟨⟨b, hbB, rfl⟩, hxP⟩
          rw [vadd_eq_add] at hxP ⊢
          exact ⟨(a, b), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hbB⟩, hxP⟩, rfl⟩, rfl⟩
      rw [hfib]; exact card_vadd_inter_cyclotomicCoset_const hcop γ₁ γ₂ hB ha ha₀
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  exact hW_P.symm.trans hW_A

/-- **Coset-partition product formula in $R[X]/\langle X^n - 1 \rangle$**: when $\gcd(l, n) = 1$,
$\{C_{l, n}(\gamma_k)\}_{k \in s}$ partitions $\mathbb{Z}/n\mathbb{Z}$, and $B$ is $l$-invariant,
the product $\overline{f}_{C_{l, n}(\gamma_1)} \cdot \overline{f}_B$ expands in the coset basis
with coefficients $m_{C_{l, n}(\gamma_1), B}(\gamma_k)$. -/
theorem cosetQuot_mul_eq_sum_partition (R : Type*) [CommRing R] {n l : ℕ} [NeZero n]
    (hcop : l.Coprime n) {ι : Type*} {s : Finset ι} {γ : ι → ZMod n}
    (hdisj : (s : Set ι).PairwiseDisjoint (fun k ↦ cyclotomicCoset n l (γ k)))
    (hcover : s.biUnion (fun k ↦ cyclotomicCoset n l (γ k)) = Finset.univ)
    (γ₁ : ZMod n) {B : Finset (ZMod n)} (hB : ∀ b ∈ B, (l : ZMod n) * b ∈ B) :
    cosetQuot R n l γ₁ * subsetQuot R B =
      ∑ k ∈ s,
        (#(((cyclotomicCoset n l γ₁) ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = γ k)) :
          R[X] ⧸ Ideal.span ({Polynomial.X ^ n - 1} : Set R[X])) *
          cosetQuot R n l (γ k) := by
  have h := subsetQuot_mul_eq_sum_partition R (P := fun k ↦ cyclotomicCoset n l (γ k))
    hdisj hcover (cyclotomicCoset n l γ₁) B
    (fun k ↦ #(((cyclotomicCoset n l γ₁) ×ˢ B).filter (fun ab ↦ ab.1 + ab.2 = γ k)))
    (fun k _ c hc ↦ card_filter_add_eq_const_on_cyclotomicCoset hcop γ₁ (γ k) hB hc
      (self_mem_cyclotomicCoset n l (γ k)))
  simpa only [← cosetQuot_def] using h

end CosetEquivariantDoubleCounting

section Witnesses

/-- Concrete cyclotomic-coset and cyclic group-ring multiplication witness in
$\mathbb{Z}/7\mathbb{Z}$ with multiplier $l = 2$: $|C_{2, 7}(1)| = |C_{2, 7}(3)| = 3$, and in
$\mathbb{Z}[X]/\langle X^7 - 1 \rangle$,
$\overline{f}_{C_{2, 7}(1)}^2 = \overline{f}_{C_{2, 7}(1)} + 2\,\overline{f}_{C_{2, 7}(3)}$. -/
theorem cyclotomicCoset_seven_two_witness :
    #(cyclotomicCoset 7 2 1) = 3 ∧ #(cyclotomicCoset 7 2 3) = 3 ∧
      cosetQuot ℤ 7 2 1 * cosetQuot ℤ 7 2 1 =
        cosetQuot ℤ 7 2 1 + 2 * cosetQuot ℤ 7 2 3 := by
  have h1 : cyclotomicCoset 7 2 1 = {1, 2, 4} := by decide
  have h3 : cyclotomicCoset 7 2 3 = {3, 6, 5} := by decide
  refine ⟨by rw [h1]; decide, by rw [h3]; decide, ?_⟩
  have hcop : (2 : ℕ).Coprime 7 := by decide
  let γ : Fin 3 → ZMod 7 := ![0, 1, 3]
  have hdisj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
      (fun k ↦ cyclotomicCoset 7 2 (γ k)) := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hcover : (Finset.univ : Finset (Fin 3)).biUnion (fun k ↦ cyclotomicCoset 7 2 (γ k)) =
      Finset.univ := by decide
  have hmul := cosetQuot_mul_eq_sum_partition ℤ hcop hdisj hcover 1
    (B := cyclotomicCoset 7 2 1) (fun _ hb ↦ natCast_mul_mem_cyclotomicCoset hb)
  rw [← cosetQuot_def ℤ 7 2 1] at hmul
  rw [hmul, Fin.sum_univ_three]
  have hc0 : #(((cyclotomicCoset 7 2 1) ×ˢ cyclotomicCoset 7 2 1).filter
      (fun ab ↦ ab.1 + ab.2 = 0)) = 0 := by decide
  have hc1 : #(((cyclotomicCoset 7 2 1) ×ˢ cyclotomicCoset 7 2 1).filter
      (fun ab ↦ ab.1 + ab.2 = 1)) = 1 := by decide
  have hc3 : #(((cyclotomicCoset 7 2 1) ×ˢ cyclotomicCoset 7 2 1).filter
      (fun ab ↦ ab.1 + ab.2 = 3)) = 2 := by decide
  change (↑(#(((cyclotomicCoset 7 2 1) ×ˢ cyclotomicCoset 7 2 1).filter
      (fun ab ↦ ab.1 + ab.2 = 0))) : _) * cosetQuot ℤ 7 2 0 +
    (↑(#(((cyclotomicCoset 7 2 1) ×ˢ cyclotomicCoset 7 2 1).filter
      (fun ab ↦ ab.1 + ab.2 = 1))) : _) * cosetQuot ℤ 7 2 1 +
    (↑(#(((cyclotomicCoset 7 2 1) ×ˢ cyclotomicCoset 7 2 1).filter
      (fun ab ↦ ab.1 + ab.2 = 3))) : _) * cosetQuot ℤ 7 2 3 = _
  rw [hc0, hc1, hc3]; simp

/-- Concrete divisor-level scaling witness in $\mathbb{Z}/15\mathbb{Z}$ ($d = 3$, $m = 5$, $l = 2$):
$|C_{2, 15}(\sigma_{3, 5}(1))| = \mathrm{ord}_{\mathbb{Z}/5\mathbb{Z}}(2) = 4$. -/
theorem cyclotomicCoset_mulScale_fifteen_witness :
    #(cyclotomicCoset (3 * 5) 2 (mulScale 3 5 1)) = 4 := by
  have hcop : (2 : ℕ).Coprime 5 := by decide
  rw [card_cyclotomicCoset_mulScale_of_isUnit hcop isUnit_one, ← card_cyclotomicCoset_one hcop]
  decide

end Witnesses

end ZMod
