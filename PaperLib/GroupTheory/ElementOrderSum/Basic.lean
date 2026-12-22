module

public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Nilpotent

import PaperLib.GroupTheory.Torsion.PiCoprimeDecomposition
import Mathlib.Tactic.Positivity

/-!
# Sums of Element Orders: Core Theory and Arithmetic Bounds

Foundational theory of the sum of element orders $\psi(M) = \sum_{x \in M} \mathrm{ord}(x)$ of a
finite monoid $M$, the cyclic element-order sum $\psi(C_n)$, and the normalized sum
$\psi'(G) = \psi(G) / \psi(C_{|G|})$ of a finite group $G$.

## Main declarations

* `Monoid.elementOrderSum`, `Nat.cyclicElementOrderSum`, `Group.normalizedElementOrderSum`: core
  definitions, `_def`/`_eq_sum`/`_of_infinite`/`_congr`/`_pos` API, monotonicity, averaging,
  divisor-totient identity `Nat.cyclicElementOrderSum_eq_sum_divisors`, and cyclic identification.
* `Monoid.elementOrderSum_prod_of_coprime`, `Nat.Coprime.cyclicElementOrderSum_mul`,
  `Group.normalizedElementOrderSum_prod_of_coprime`, `Subgroup.mulEquivProdOfNormalIsComplement`,
  `Monoid.elementOrderSum_eq_mul_of_normal_isComplement`,
  `Group.normalizedElementOrderSum_eq_mul_of_normal_isComplement`,
  `Monoid.elementOrderSum_pi_of_pairwise_coprime`,
  `Group.normalizedElementOrderSum_pi_of_pairwise_coprime`: coprime direct-product multiplicativity.
* `Nat.Prime.add_one_mul_cyclicElementOrderSum_pow`, `Nat.Prime.cyclicElementOrderSum_pow`,
  `Nat.Prime.cast_cyclicElementOrderSum_pow`, `Nat.cyclicElementOrderSum_eq_prod_primeFactors`,
  `Nat.eq_minFac_pow_of_minFac_eq_maxPrimeFac`, `Nat.div_mul_sq_lt_cyclicElementOrderSum`,
  `Nat.div_mul_sq_le_cyclicElementOrderSum`, `Nat.Prime.pow_div_cyclicElementOrderSum_le`,
  `Nat.Prime.pow_div_cyclicElementOrderSum_eq_iff`: prime-power closed forms, telescoping bounds
  via `Nat.minFac` and `Nat.maxPrimeFac`, and the sharp $3 / 7$ odd prime-power ratio bound.
* `IsPGroup.normalizedElementOrderSum_le_one`, `Group.IsNilpotent.sylowChoiceDirectProductEquiv`,
  `Group.IsNilpotent.normalizedElementOrderSum_eq_prod_sylow`,
  `Group.IsNilpotent.normalizedElementOrderSum_le_sylow`: Sylow product decomposition and dominance
  for finite nilpotent groups.
* `Monoid.elementOrderSum_subgroup_prod_of_coprime`,
  `Monoid.seven_mul_elementOrderSum_subgroup_le_of_isCyclic_odd_card`,
  `Monoid.elementOrderSum_subgroup_div_le_of_isCyclic_card_eq_two_pow`,
  `Nat.two_pow_sub_one_add_one_div_le_one_div_three`,
  `Nat.one_div_seven_lt_two_pow_sub_one_add_one_div`,
  `Monoid.elementOrderSum_subgroup_div_le_one_div_three_of_isCyclic_card_eq_two_pow`,
  `Monoid.elementOrderSum_subgroup_div_eq_one_div_three_iff_of_isCyclic_card_eq_two_pow`: coprime
  subgroup splitting and cyclic proper-subgroup ratio bounds.
-/

@[expose] public section

/-! ### Core Definitions and APIs -/

section CoreDefinitions

/-- The sum of element orders $\psi(M) = \sum_{x \in M} \mathrm{ord}(x)$ of a finite monoid $M$,
equal to $0$ on all infinite monoids. -/
noncomputable def Monoid.elementOrderSum (M : Type*) [Monoid M] : ℕ :=
  @dite ℕ (Finite M) (Classical.propDecidable (Finite M))
    (fun _ ↦ let _ := Fintype.ofFinite M; ∑ x : M, orderOf x) (fun _ ↦ 0)

/-- Definitional formula for `Monoid.elementOrderSum`. -/
lemma Monoid.elementOrderSum_def (M : Type*) [Monoid M] :
    Monoid.elementOrderSum M =
      @dite ℕ (Finite M) (Classical.propDecidable (Finite M))
        (fun _ ↦ let _ := Fintype.ofFinite M; ∑ x : M, orderOf x) (fun _ ↦ 0) := rfl

/-- For a `Fintype` monoid $M$, `Monoid.elementOrderSum M = ∑ x : M, orderOf x`. -/
theorem Monoid.elementOrderSum_eq_sum (M : Type*) [Monoid M] [Fintype M] :
    Monoid.elementOrderSum M = ∑ x : M, orderOf x := by
  rw [Monoid.elementOrderSum_def]; split_ifs with h; · convert rfl
  · exact (h inferInstance).elim

/-- On any infinite monoid $M$, `Monoid.elementOrderSum M = 0`. -/
@[simp, grind =]
theorem Monoid.elementOrderSum_of_infinite (M : Type*) [Monoid M] [Infinite M] :
    Monoid.elementOrderSum M = 0 := by
  rw [Monoid.elementOrderSum_def]; split_ifs with h; · exact (not_finite M).elim
  · rfl

/-- Isomorphic monoids have equal element-order sums. -/
theorem Monoid.elementOrderSum_congr {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    Monoid.elementOrderSum M = Monoid.elementOrderSum N := by
  by_cases hM : Finite M
  · have : Finite N := Finite.of_equiv M e.toEquiv
    let _ := Fintype.ofFinite M; let _ := Fintype.ofFinite N
    rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
    exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦ (e.orderOf_eq x).symm
  · have : Infinite M := not_finite_iff_infinite.mp hM
    have : Infinite N := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

/-- Every finite monoid has positive element-order sum. -/
theorem Monoid.elementOrderSum_pos (M : Type*) [Monoid M] [Finite M] :
    0 < Monoid.elementOrderSum M := by
  let _ := Fintype.ofFinite M; rw [Monoid.elementOrderSum_eq_sum]
  exact lt_of_lt_of_le (by simp : 0 < orderOf (1 : M))
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (1 : M)))

/-- For any finite left-cancellative monoid $M$, $|M| \le \psi(M)$. -/
theorem Monoid.card_le_elementOrderSum (M : Type*) [LeftCancelMonoid M] [Finite M] :
    Nat.card M ≤ Monoid.elementOrderSum M := by
  let _ := Fintype.ofFinite M; rw [Monoid.elementOrderSum_eq_sum, Nat.card_eq_fintype_card]
  simpa using Finset.sum_le_sum (f := fun _ : M ↦ 1) (g := fun x : M ↦ orderOf x)
    (s := Finset.univ) fun x _ ↦ Nat.succ_le_of_lt (orderOf_pos x)

/-- For any nontrivial finite left-cancellative monoid $M$, $|M| < \psi(M)$. -/
theorem Monoid.card_lt_elementOrderSum (M : Type*) [LeftCancelMonoid M] [Finite M]
    [Nontrivial M] : Nat.card M < Monoid.elementOrderSum M := by
  let _ := Fintype.ofFinite M; obtain ⟨x, hx⟩ := exists_ne (1 : M)
  have hx2 : 1 < orderOf x :=
    lt_of_le_of_ne (orderOf_pos x) (Ne.symm (mt orderOf_eq_one_iff.mp hx))
  rw [Monoid.elementOrderSum_eq_sum, Nat.card_eq_fintype_card]
  simpa using Finset.sum_lt_sum (f := fun _ : M ↦ 1) (g := fun x : M ↦ orderOf x)
    (s := Finset.univ) (fun y _ ↦ Nat.succ_le_of_lt (orderOf_pos y)) ⟨x, Finset.mem_univ x, hx2⟩

/-- The trivial subgroup has element-order sum equal to $1$. -/
@[simp, grind =]
theorem Monoid.elementOrderSum_bot (G : Type*) [Group G] :
    Monoid.elementOrderSum (⊥ : Subgroup G) = 1 := by
  rw [Monoid.elementOrderSum_eq_sum, Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : (⊥ : Subgroup G)) 1, orderOf_one]

/-- An injective monoid homomorphism between finite monoids satisfies $\psi(M) \le \psi(N)$. -/
theorem Monoid.elementOrderSum_le_of_injective {M N : Type*} [Monoid M] [Monoid N]
    [Finite M] [Finite N] (f : M →* N) (hf : Function.Injective f) :
    Monoid.elementOrderSum M ≤ Monoid.elementOrderSum N := by
  classical
  let _ := Fintype.ofFinite M; let _ := Fintype.ofFinite N
  rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum]
  calc
    ∑ x : M, orderOf x = ∑ x : M, orderOf (f x) :=
      Finset.sum_congr rfl fun x _ ↦ (orderOf_injective f hf x).symm
    _ = ∑ y ∈ Finset.univ.image f, orderOf y := (Finset.sum_image fun _ _ _ _ h ↦ hf h).symm
    _ ≤ ∑ y : N, orderOf y := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- Monotonicity of `Monoid.elementOrderSum` along subgroup inclusion in a finite group. -/
theorem Monoid.elementOrderSum_subgroup_le {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) : Monoid.elementOrderSum H ≤ Monoid.elementOrderSum K :=
  Monoid.elementOrderSum_le_of_injective (Subgroup.inclusion hHK) (Subgroup.inclusion_injective hHK)

/-- Every proper subgroup $K < \top$ of a finite group lies inside a maximal subgroup $M$ with
$\psi(K) \le \psi(M)$. -/
theorem Subgroup.exists_le_isCoatom_and_elementOrderSum_le {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} (hK : K < ⊤) :
    ∃ M : Subgroup G, K ≤ M ∧ IsCoatom M ∧
      Monoid.elementOrderSum K ≤ Monoid.elementOrderSum M := by
  obtain ⟨M, hM, hKM⟩ := (eq_top_or_exists_le_coatom K).resolve_left hK.ne
  exact ⟨M, hKM, hM, Monoid.elementOrderSum_subgroup_le hKM⟩

/-- Averaging principle: if $c \cdot |M| < \psi(M)$ for finite $M$, some $x \in M$ has
$c < \mathrm{ord}(x)$. -/
theorem Monoid.exists_orderOf_gt_of_lt_elementOrderSum {M : Type*} [Monoid M] [Finite M]
    {c : ℚ} (h : c * (Nat.card M : ℚ) < (Monoid.elementOrderSum M : ℚ)) :
    ∃ x : M, c < (orderOf x : ℚ) := by
  by_contra hall; push Not at hall; let _ := Fintype.ofFinite M
  have hle : (Monoid.elementOrderSum M : ℚ) ≤ c * (Nat.card M : ℚ) := by
    rw [Monoid.elementOrderSum_eq_sum, Nat.card_eq_fintype_card, Nat.cast_sum]
    exact (Finset.sum_le_sum fun x _ ↦ hall x).trans_eq (by simp [mul_comm])
  linarith

/-- The cyclic element-order sum $\psi(C_n) = \psi(\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z}))$
(equal to $0$ at $n = 0$). -/
noncomputable def Nat.cyclicElementOrderSum (n : ℕ) : ℕ :=
  Monoid.elementOrderSum (Multiplicative (ZMod n))

/-- Definitional formula for `Nat.cyclicElementOrderSum`. -/
lemma Nat.cyclicElementOrderSum_def (n : ℕ) :
    Nat.cyclicElementOrderSum n = Monoid.elementOrderSum (Multiplicative (ZMod n)) := rfl

/-- `Nat.cyclicElementOrderSum 0 = 0` since `Multiplicative (ZMod 0)` is infinite. -/
@[simp, grind =]
theorem Nat.cyclicElementOrderSum_zero : Nat.cyclicElementOrderSum 0 = 0 :=
  Monoid.elementOrderSum_of_infinite (Multiplicative (ZMod 0))

/-- `Nat.cyclicElementOrderSum 1 = 1`. -/
@[simp, grind =]
theorem Nat.cyclicElementOrderSum_one : Nat.cyclicElementOrderSum 1 = 1 := by
  rw [Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum, Finset.univ_unique,
    Finset.sum_singleton, Subsingleton.elim (default : Multiplicative (ZMod 1)) 1, orderOf_one]

/-- For every positive $n$, `0 < Nat.cyclicElementOrderSum n`. -/
theorem Nat.cyclicElementOrderSum_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.cyclicElementOrderSum n :=
  have : NeZero n := ⟨hn.ne'⟩; Monoid.elementOrderSum_pos (Multiplicative (ZMod n))

/-- For $n > 0$, $\psi(C_n) = \sum_{d \mid n} d \cdot \varphi(d)$. -/
theorem Nat.cyclicElementOrderSum_eq_sum_divisors {n : ℕ} (hn : 0 < n) :
    Nat.cyclicElementOrderSum n = ∑ d ∈ n.divisors, d * d.totient := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_multiplicative, ZMod.card n]
  rw [Nat.cyclicElementOrderSum_def, Monoid.elementOrderSum_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun x : Multiplicative (ZMod n) ↦ orderOf x)
      (t := n.divisors) fun x _ ↦
        Nat.mem_divisors.mpr ⟨by have h := orderOf_dvd_card (x := x); rwa [hcard] at h, hn.ne'⟩]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ Fintype.card (Multiplicative (ZMod n)) :=
    hcard.symm ▸ Nat.dvd_of_mem_divisors hd
  rw [Finset.sum_congr rfl fun _ hx ↦ (Finset.mem_filter.mp hx).2, Finset.sum_const, smul_eq_mul,
    IsCyclic.card_orderOf_eq_totient hd_dvd, mul_comm]

/-- Divisibility monotonicity: if $d \mid n$ with $n > 0$, then $\psi(C_d) \le \psi(C_n)$. -/
theorem Nat.cyclicElementOrderSum_mono_dvd {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) :
    Nat.cyclicElementOrderSum d ≤ Nat.cyclicElementOrderSum n := by
  rw [Nat.cyclicElementOrderSum_eq_sum_divisors (Nat.pos_of_dvd_of_pos hd hn),
    Nat.cyclicElementOrderSum_eq_sum_divisors hn]
  exact Finset.sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hn.ne' hd)

/-- For every cyclic group $G$, $\psi(G) = \psi(C_{|G|})$ (including the infinite case). -/
theorem IsCyclic.elementOrderSum_eq (G : Type*) [Group G] [IsCyclic G] :
    Monoid.elementOrderSum G = Nat.cyclicElementOrderSum (Nat.card G) :=
  (Monoid.elementOrderSum_congr (zmodCyclicMulEquiv ‹IsCyclic G›)).symm

/-- Normalized element-order sum $\psi'(G) = \psi(G) / \psi(C_{|G|}) \in \mathbb{Q}$ ($0$ when
infinite). -/
noncomputable def Group.normalizedElementOrderSum (G : Type*) [Group G] : ℚ :=
  (Monoid.elementOrderSum G : ℚ) / (Nat.cyclicElementOrderSum (Nat.card G) : ℚ)

/-- Definitional formula for `Group.normalizedElementOrderSum`. -/
lemma Group.normalizedElementOrderSum_def (G : Type*) [Group G] :
    Group.normalizedElementOrderSum G =
      (Monoid.elementOrderSum G : ℚ) / (Nat.cyclicElementOrderSum (Nat.card G) : ℚ) := rfl

/-- On any infinite group $G$, `Group.normalizedElementOrderSum G = 0`. -/
@[simp, grind =]
theorem Group.normalizedElementOrderSum_of_infinite (G : Type*) [Group G] [Infinite G] :
    Group.normalizedElementOrderSum G = 0 := by simp [Group.normalizedElementOrderSum_def]

/-- Isomorphic groups have equal normalized element-order sums. -/
theorem Group.normalizedElementOrderSum_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.normalizedElementOrderSum G = Group.normalizedElementOrderSum H := by
  rw [Group.normalizedElementOrderSum_def, Group.normalizedElementOrderSum_def,
    Monoid.elementOrderSum_congr e, Nat.card_congr e.toEquiv]

/-- Every finite group has positive normalized element-order sum. -/
theorem Group.normalizedElementOrderSum_pos (G : Type*) [Group G] [Finite G] :
    0 < Group.normalizedElementOrderSum G :=
  div_pos (Nat.cast_pos.mpr (Monoid.elementOrderSum_pos G))
    (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))

/-- Every finite cyclic group has normalized element-order sum equal to $1$. -/
theorem IsCyclic.normalizedElementOrderSum_eq_one (G : Type*) [Group G] [Finite G] [IsCyclic G] :
    Group.normalizedElementOrderSum G = 1 := by
  rw [Group.normalizedElementOrderSum_def, IsCyclic.elementOrderSum_eq G]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos).ne')

/-- For every nonzero $n$, `Group.normalizedElementOrderSum (Multiplicative (ZMod n)) = 1`. -/
@[simp]
theorem Group.normalizedElementOrderSum_multiplicative_zmod (n : ℕ) [NeZero n] :
    Group.normalizedElementOrderSum (Multiplicative (ZMod n)) = 1 :=
  IsCyclic.normalizedElementOrderSum_eq_one (Multiplicative (ZMod n))

end CoreDefinitions

/-! ### Coprime Direct-Product Multiplicativity -/

section CoprimeMultiplicativity

/-- For finite groups $G, H$ with $\gcd(|G|, |H|) = 1$, $\psi(G \times H) = \psi(G) \psi(H)$. -/
theorem Monoid.elementOrderSum_prod_of_coprime {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    Monoid.elementOrderSum (G × H) = Monoid.elementOrderSum G * Monoid.elementOrderSum H := by
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
  rw [Monoid.elementOrderSum_eq_sum, Monoid.elementOrderSum_eq_sum,
    Monoid.elementOrderSum_eq_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Prod.orderOf_mk, ((hcop.coprime_dvd_left (orderOf_dvd_natCard g)).coprime_dvd_right
    (orderOf_dvd_natCard h)).lcm_eq_mul]

/-- Multiplicativity of $\psi(C_n)$ on coprime natural numbers (including $m = 0$ or $n = 0$). -/
theorem Nat.Coprime.cyclicElementOrderSum_mul {m n : ℕ} (hcop : m.Coprime n) :
    Nat.cyclicElementOrderSum (m * n) =
      Nat.cyclicElementOrderSum m * Nat.cyclicElementOrderSum n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have : NeZero m := ⟨hm⟩; have : NeZero n := ⟨hn⟩; have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  let eProd : Multiplicative (ZMod m × ZMod n) ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
    ⟨⟨fun x ↦ (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2), fun y ↦ .ofAdd (y.1.toAdd, y.2.toAdd),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcard : ∀ k : ℕ, [NeZero k] → Nat.card (Multiplicative (ZMod k)) = k := fun k _ ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card k]
  rw [Nat.cyclicElementOrderSum_def,
    Monoid.elementOrderSum_congr ((ZMod.chineseRemainder hcop).toAddEquiv.toMultiplicative.trans
      eProd), Monoid.elementOrderSum_prod_of_coprime (by rwa [hcard m, hcard n])]
  rfl

/-- For finite groups $G, H$ with $\gcd(|G|, |H|) = 1$, $\psi'(G \times H) = \psi'(G) \psi'(H)$. -/
theorem Group.normalizedElementOrderSum_prod_of_coprime {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    Group.normalizedElementOrderSum (G × H) =
      Group.normalizedElementOrderSum G * Group.normalizedElementOrderSum H := by
  simp only [Group.normalizedElementOrderSum_def, Monoid.elementOrderSum_prod_of_coprime hcop,
    Nat.card_prod, hcop.cyclicElementOrderSum_mul]; push_cast; ring

/-- Canonical isomorphism $A \times B \simeq^* G$ via $(a, b) \mapsto a b$ for normal complementary
subgroups $A, B \unlhd G$. -/
noncomputable def Subgroup.mulEquivProdOfNormalIsComplement {G : Type*} [Group G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B) : A × B ≃* G :=
  MulEquiv.ofBijective
    ({ toFun := fun x ↦ (x.1 : G) * (x.2 : G)
       map_one' := mul_one 1
       map_mul' := fun x y ↦ by
         have hcomm := Subgroup.commute_of_normal_of_disjoint A B inferInstance inferInstance
           hcompl.disjoint (y.1 : G) (x.2 : G) y.1.property x.2.property
         rw [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc,
           ← mul_assoc (y.1 : G), hcomm.eq, mul_assoc, mul_assoc] } : A × B →* G)
    hcompl

/-- Applying `Subgroup.mulEquivProdOfNormalIsComplement` multiplies the components in $G$. -/
@[simp, grind =]
theorem Subgroup.mulEquivProdOfNormalIsComplement_apply {G : Type*} [Group G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B) (x : A × B) :
    Subgroup.mulEquivProdOfNormalIsComplement hcompl x = (x.1 : G) * (x.2 : G) := rfl

/-- Applying the inverse of `Subgroup.mulEquivProdOfNormalIsComplement` to $a b$ gives $(a, b)$. -/
@[simp, grind =]
theorem Subgroup.mulEquivProdOfNormalIsComplement_symm_apply_mul {G : Type*} [Group G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B) (a : A) (b : B) :
    (Subgroup.mulEquivProdOfNormalIsComplement hcompl).symm ((a : G) * (b : G)) = (a, b) := by
  rw [← Subgroup.mulEquivProdOfNormalIsComplement_apply hcompl (a, b), MulEquiv.symm_apply_apply]

/-- Internal coprime direct-product multiplicativity for $\psi$ along normal complements. -/
theorem Monoid.elementOrderSum_eq_mul_of_normal_isComplement {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Monoid.elementOrderSum G = Monoid.elementOrderSum A * Monoid.elementOrderSum B := by
  rw [← Monoid.elementOrderSum_congr (Subgroup.mulEquivProdOfNormalIsComplement hcompl),
    Monoid.elementOrderSum_prod_of_coprime hcop]

/-- Internal coprime direct-product multiplicativity for $\psi'$ along normal complements. -/
theorem Group.normalizedElementOrderSum_eq_mul_of_normal_isComplement {G : Type*} [Group G]
    [Finite G] {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Group.normalizedElementOrderSum G =
      Group.normalizedElementOrderSum A * Group.normalizedElementOrderSum B := by
  rw [← Group.normalizedElementOrderSum_congr (Subgroup.mulEquivProdOfNormalIsComplement hcompl),
    Group.normalizedElementOrderSum_prod_of_coprime hcop]

private lemma cyclicElementOrderSum_finset_prod {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ (a i).Coprime (a j)) :
    Nat.cyclicElementOrderSum (∏ i ∈ s, a i) = ∏ i ∈ s, Nat.cyclicElementOrderSum (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, (Nat.Coprime.prod_right fun j hj ↦
      hcop (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
        fun hij ↦ hi (hij ▸ hj)).cyclicElementOrderSum_mul,
      ih (hcop.mono (Finset.subset_insert i s))]

/-- Indexed coprime direct-product multiplicativity: $\psi(\prod_i G_i) = \prod_i \psi(G_i)$. -/
theorem Monoid.elementOrderSum_pi_of_pairwise_coprime {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    Monoid.elementOrderSum (∀ i, G i) = ∏ i, Monoid.elementOrderSum (G i) := by
  classical
  let _ (i : ι) := Fintype.ofFinite (G i)
  rw [Monoid.elementOrderSum_eq_sum]; simp_rw [Monoid.elementOrderSum_eq_sum]; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ Nat.dvd_antisymm ?_ ?_
  · refine orderOf_dvd_of_pow_eq_one (funext fun i ↦ ?_)
    rw [Pi.pow_apply, Pi.one_apply]
    exact orderOf_dvd_iff_pow_eq_one.mp
      (Finset.dvd_prod_of_mem (fun j ↦ orderOf (f j)) (Finset.mem_univ i))
  · have hord_cop : Pairwise fun i j ↦ (orderOf (f i)).Coprime (orderOf (f j)) := fun i j hij ↦
      ((hcop hij).coprime_dvd_left (orderOf_dvd_natCard (f i))).coprime_dvd_right
        (orderOf_dvd_natCard (f j))
    suffices ∀ s : Finset ι, ∏ i ∈ s, orderOf (f i) ∣ orderOf f from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hcop_a : (orderOf (f a)).Coprime (∏ b ∈ s, orderOf (f b)) :=
        Nat.Coprime.prod_right fun b hb ↦ hord_cop fun hab ↦ ha (hab ▸ hb)
      exact hcop_a.mul_dvd_of_dvd_of_dvd
        (orderOf_dvd_of_pow_eq_one
          (by simpa [Pi.pow_apply] using congr_fun (pow_orderOf_eq_one f) a)) ih

/-- Indexed coprime direct-product multiplicativity: $\psi'(\prod_i G_i) = \prod_i \psi'(G_i)$. -/
theorem Group.normalizedElementOrderSum_pi_of_pairwise_coprime {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    Group.normalizedElementOrderSum (∀ i, G i) = ∏ i, Group.normalizedElementOrderSum (G i) := by
  simp only [Group.normalizedElementOrderSum_def,
    Monoid.elementOrderSum_pi_of_pairwise_coprime hcop, Nat.card_pi,
    cyclicElementOrderSum_finset_prod Finset.univ (fun i ↦ Nat.card (G i))
      (fun _ _ _ _ hij ↦ hcop hij), Nat.cast_prod, Finset.prod_div_distrib]

end CoprimeMultiplicativity

/-! ### Prime-Power Closed Forms and Prime-Divisor Lower Bounds -/

section PrimePowerAndBounds

/-- Closed-form identity $(p + 1) \psi(C_{p^n}) = p^{2 n + 1} + 1$ for prime $p$. -/
theorem Nat.Prime.add_one_mul_cyclicElementOrderSum_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p + 1) * Nat.cyclicElementOrderSum (p ^ n) = p ^ (2 * n + 1) + 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : Nat.cyclicElementOrderSum (p ^ (k + 1)) =
        Nat.cyclicElementOrderSum (p ^ k) + p ^ (k + 1) * (p ^ (k + 1)).totient := by
      rw [Nat.cyclicElementOrderSum_eq_sum_divisors (pow_pos hp.pos _),
        Nat.cyclicElementOrderSum_eq_sum_divisors (pow_pos hp.pos _),
        Nat.divisors_prime_pow hp, Nat.divisors_prime_pow hp,
        Finset.sum_map, Finset.sum_map, Finset.sum_range_succ]; rfl
    rw [hstep, mul_add, ih, (by simpa using Nat.totient_prime_pow hp (Nat.succ_pos k) :
      (p ^ (k + 1)).totient = p ^ k * (p - 1))]
    have hp1 : 1 ≤ p := hp.one_le; zify [hp1]; ring

/-- Closed-form formula $\psi(C_{p^n}) = (p^{2 n + 1} + 1) / (p + 1)$ in $\mathbb{N}$. -/
theorem Nat.Prime.cyclicElementOrderSum_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.cyclicElementOrderSum (p ^ n) = (p ^ (2 * n + 1) + 1) / (p + 1) := by
  rw [← hp.add_one_mul_cyclicElementOrderSum_pow n, Nat.mul_div_cancel_left _ (Nat.succ_pos p)]

/-- Rational closed-form formula $\psi(C_{p^n}) = (p^{2 n + 1} + 1) / (p + 1)$ in $\mathbb{Q}$. -/
theorem Nat.Prime.cast_cyclicElementOrderSum_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.cyclicElementOrderSum (p ^ n) : ℚ) = ((p : ℚ) ^ (2 * n + 1) + 1) / ((p : ℚ) + 1) := by
  rw [eq_div_iff (by positivity : ((p : ℚ) + 1) ≠ 0), mul_comm]
  exact_mod_cast hp.add_one_mul_cyclicElementOrderSum_pow n

/-- Prime-power factorization $\psi(C_n) = \prod_{p \mid n} \psi(C_{p^{\nu_p(n)}})$ for $n > 0$. -/
theorem Nat.cyclicElementOrderSum_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    Nat.cyclicElementOrderSum n =
      ∏ p ∈ n.primeFactors, Nat.cyclicElementOrderSum (p ^ n.factorization p) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  exact cyclicElementOrderSum_finset_prod n.primeFactors (fun p ↦ p ^ n.factorization p)
    fun p hp q hq hpq ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

/-- If $n > 1$ satisfies `n.minFac = n.maxPrimeFac`, then $n$ is a power of `n.minFac`. -/
theorem Nat.eq_minFac_pow_of_minFac_eq_maxPrimeFac {n : ℕ} (hn : 1 < n)
    (heq : n.minFac = n.maxPrimeFac) : n = n.minFac ^ n.factorization n.minFac := by
  have hpf : n.primeFactors = {n.minFac} := by
    ext p; simp only [Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun ⟨hp, hdvd, _⟩ ↦ le_antisymm (heq ▸ Nat.le_maxPrimeFac (by omega) hp hdvd)
        (Nat.minFac_le_of_dvd hp.two_le hdvd),
      fun h ↦ h ▸ ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n, by omega⟩⟩
  simpa [hpf] using Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)

private lemma finset_min_div_max_add_one_le_prod (s : Finset ℕ) (hs : s.Nonempty)
    (hpos : ∀ a ∈ s, 0 < a) :
    (s.min' hs : ℚ) / ((s.max' hs : ℚ) + 1) ≤ ∏ a ∈ s, (a : ℚ) / ((a : ℚ) + 1) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    let m := s.max' hs; have hm_mem : m ∈ s := Finset.max'_mem s hs
    have hm_pos : (0 : ℚ) < m := Nat.cast_pos.mpr (hpos m hm_mem)
    by_cases hsub : (s.erase m).Nonempty
    · have hih := ih (s.erase m).card (hn ▸ Finset.card_erase_lt_of_mem hm_mem) (s.erase m) hsub
        (fun a ha ↦ hpos a (Finset.mem_of_mem_erase ha)) rfl
      have hmin_eq : (s.erase m).min' hsub = s.min' hs := le_antisymm
        (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨fun hmin_m ↦ by
          obtain ⟨b, hb⟩ := hsub
          exact (Finset.mem_erase.mp hb).1 (le_antisymm
            (Finset.le_max' s b (Finset.mem_of_mem_erase hb))
            (hmin_m ▸ Finset.min'_le s b (Finset.mem_of_mem_erase hb))), Finset.min'_mem s hs⟩))
        (Finset.min'_le _ _ (Finset.mem_of_mem_erase (Finset.min'_mem _ hsub)))
      have hmax_le : ((s.erase m).max' hsub : ℚ) + 1 ≤ (m : ℚ) := by
        have hmem := Finset.max'_mem (s.erase m) hsub
        exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne
          (Finset.le_max' s _ (Finset.mem_of_mem_erase hmem)) (Finset.mem_erase.mp hmem).1)
      rw [← Finset.mul_prod_erase s _ hm_mem]
      calc
        (s.min' hs : ℚ) / ((m : ℚ) + 1)
            = ((m : ℚ) / ((m : ℚ) + 1)) * ((s.min' hs : ℚ) / (m : ℚ)) := by field_simp
        _ ≤ ((m : ℚ) / ((m : ℚ) + 1)) *
              (((s.erase m).min' hsub : ℚ) / (((s.erase m).max' hsub : ℚ) + 1)) := by
              rw [hmin_eq]; exact mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hmax_le)
                (by positivity)
        _ ≤ ((m : ℚ) / ((m : ℚ) + 1)) * ∏ a ∈ s.erase m, (a : ℚ) / ((a : ℚ) + 1) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty] at hsub
      have hs_eq : s = {m} := by
        ext a; simp only [Finset.mem_singleton]
        refine ⟨fun ha ↦ by_contra fun ham ↦ ?_, fun ha ↦ ha ▸ hm_mem⟩
        have : a ∈ s.erase m := Finset.mem_erase.mpr ⟨ham, ha⟩; simp [hsub] at this
      have hmin_eq : s.min' hs = m := le_antisymm (Finset.min'_le s m hm_mem)
        (Finset.mem_singleton.mp (hs_eq ▸ Finset.min'_mem s hs)).ge
      rw [hmin_eq]; conv_rhs => rw [hs_eq, Finset.prod_singleton]

/-- Strict prime-divisor lower bound $\frac{q}{p + 1} n^2 < \psi(C_n)$ for $n > 1$, where
$q = \mathrm{minFac}(n)$ and $p = \mathrm{maxPrimeFac}(n)$. -/
theorem Nat.div_mul_sq_lt_cyclicElementOrderSum {n : ℕ} (hn : 1 < n) :
    ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (n : ℚ) ^ 2 <
      (Nat.cyclicElementOrderSum n : ℚ) := by
  have hs : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hn
  have hmin : n.primeFactors.min' hs = n.minFac := le_antisymm
    (Finset.min'_le _ _ (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n,
      by omega⟩))
    (by obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp (Finset.min'_mem _ hs)
        exact Nat.minFac_le_of_dvd hp.two_le hdvd)
  have hmax : n.primeFactors.max' hs = n.maxPrimeFac := le_antisymm
    (by obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem _ hs)
        exact Nat.le_maxPrimeFac (by omega) hp hdvd)
    (Finset.le_max' _ _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_maxPrimeFac_of_one_lt hn,
      Nat.maxPrimeFac_dvd, by omega⟩))
  have htele : ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) ≤
      ∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) + 1) := by
    rw [← hmin, ← hmax]
    exact finset_min_div_max_add_one_le_prod n.primeFactors hs fun p hp ↦
      (Nat.prime_of_mem_primeFactors hp).pos
  have hfac_sq : (n : ℚ) ^ 2 = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) ^ 2 := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)]
    rw [Nat.cast_prod, Finset.prod_pow]
  have hterm_lt : ∀ p ∈ n.primeFactors,
      ((p : ℚ) / ((p : ℚ) + 1)) * ((p ^ n.factorization p : ℕ) : ℚ) ^ 2 <
        (Nat.cyclicElementOrderSum (p ^ n.factorization p) : ℚ) := fun p hp ↦ by
    rw [(Nat.prime_of_mem_primeFactors hp).cast_cyclicElementOrderSum_pow, div_mul_eq_mul_div]
    have heq : (p : ℚ) * ((p ^ n.factorization p : ℕ) : ℚ) ^ 2 =
        (p : ℚ) ^ (2 * n.factorization p + 1) := by
      push_cast; rw [pow_add, pow_one, ← pow_mul, mul_comm (n.factorization p) 2]; ring
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  calc
    ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (n : ℚ) ^ 2
        ≤ (∏ p ∈ n.primeFactors, (p : ℚ) / ((p : ℚ) + 1)) * (n : ℚ) ^ 2 :=
          mul_le_mul_of_nonneg_right htele (sq_nonneg _)
    _ = ∏ p ∈ n.primeFactors,
          ((p : ℚ) / ((p : ℚ) + 1)) * ((p ^ n.factorization p : ℕ) : ℚ) ^ 2 := by
          rw [hfac_sq, Finset.prod_mul_distrib]
    _ < ∏ p ∈ n.primeFactors, (Nat.cyclicElementOrderSum (p ^ n.factorization p) : ℚ) :=
          Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ by
            have := (Nat.prime_of_mem_primeFactors hp).pos; positivity) hterm_lt hs
    _ = (Nat.cyclicElementOrderSum n : ℚ) := by
          rw [Nat.cyclicElementOrderSum_eq_prod_primeFactors (by omega), Nat.cast_prod]

/-- Non-strict prime-divisor lower bound $\frac{q}{p + 1} n^2 \le \psi(C_n)$ for $n > 1$. -/
theorem Nat.div_mul_sq_le_cyclicElementOrderSum {n : ℕ} (hn : 1 < n) :
    ((n.minFac : ℚ) / ((n.maxPrimeFac : ℚ) + 1)) * (n : ℚ) ^ 2 ≤
      (Nat.cyclicElementOrderSum n : ℚ) :=
  (Nat.div_mul_sq_lt_cyclicElementOrderSum hn).le

end PrimePowerAndBounds

/-! ### Odd Prime-Power Cyclic Ratio Bound -/

section OddPrimePowerRatio

private lemma odd_prime_pow_ratio_diff (p n : ℕ) :
    3 * ((p : ℚ) ^ (2 * n + 1) + 1) - 7 * ((p : ℚ) ^ n * ((p : ℚ) + 1)) =
      ((p : ℚ) - 3) * ((p : ℚ) ^ n * (3 * (p : ℚ) ^ n - 7)) +
        ((p : ℚ) ^ n - 3) * (9 * (p : ℚ) ^ n - 1) := by
  rw [(by rw [pow_succ', pow_mul'] : (p : ℚ) ^ (2 * n + 1) = (p : ℚ) * ((p : ℚ) ^ n) ^ 2)]; ring

/-- For every odd prime $p > 2$ and exponent $n \ge 1$, $p^n / \psi(C_{p^n}) \le 3 / 7$. -/
theorem Nat.Prime.pow_div_cyclicElementOrderSum_le {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) :
    ((p ^ n : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ n) : ℚ) ≤ 3 / 7 := by
  have hpos : (0 : ℚ) < (Nat.cyclicElementOrderSum (p ^ n) : ℚ) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos hp.pos n))
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 7), hp.cast_cyclicElementOrderSum_pow n,
    mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℚ) < (p : ℚ) + 1)]
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
  have hpn3 : (3 : ℚ) ≤ (p : ℚ) ^ n := by
    exact_mod_cast le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hdiff := odd_prime_pow_ratio_diff p n
  have ht1 : 0 ≤ ((p : ℚ) - 3) * ((p : ℚ) ^ n * (3 * (p : ℚ) ^ n - 7)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have ht2 : 0 ≤ ((p : ℚ) ^ n - 3) * (9 * (p : ℚ) ^ n - 1) := by nlinarith
  push_cast; linarith

/-- For every odd prime $p > 2$ and exponent $n \ge 1$,
$p^n / \psi(C_{p^n}) = 3 / 7$ holds if and only if $p = 3$ and $n = 1$. -/
theorem Nat.Prime.pow_div_cyclicElementOrderSum_eq_iff {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hn : 1 ≤ n) :
    ((p ^ n : ℕ) : ℚ) / (Nat.cyclicElementOrderSum (p ^ n) : ℚ) = 3 / 7 ↔ p = 3 ∧ n = 1 := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rw [hp.cast_cyclicElementOrderSum_pow 1]; norm_num⟩
  have hpos : (0 : ℚ) < (Nat.cyclicElementOrderSum (p ^ n) : ℚ) :=
    Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos (pow_pos hp.pos n))
  rw [div_eq_div_iff hpos.ne' (by norm_num : (7 : ℚ) ≠ 0), hp.cast_cyclicElementOrderSum_pow n,
    mul_div_assoc', eq_div_iff (by positivity : ((p : ℚ) + 1) ≠ 0)] at heq
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2
  have hpn3 : (3 : ℚ) ≤ (p : ℚ) ^ n := by
    exact_mod_cast le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hdiff := odd_prime_pow_ratio_diff p n
  have hzero : ((p : ℚ) - 3) * ((p : ℚ) ^ n * (3 * (p : ℚ) ^ n - 7)) +
      ((p : ℚ) ^ n - 3) * (9 * (p : ℚ) ^ n - 1) = 0 := by push_cast at heq; linarith
  have ht1 : 0 ≤ ((p : ℚ) - 3) * ((p : ℚ) ^ n * (3 * (p : ℚ) ^ n - 7)) :=
    mul_nonneg (by linarith) (by nlinarith)
  have ht2 : 0 ≤ ((p : ℚ) ^ n - 3) * (9 * (p : ℚ) ^ n - 1) := by nlinarith
  have hpos_fac : (0 : ℚ) < (p : ℚ) ^ n * (3 * (p : ℚ) ^ n - 7) := by nlinarith
  have hp_nat : p = 3 := by exact_mod_cast (by nlinarith : (p : ℚ) = 3)
  have hpn_eq : (p : ℚ) ^ n = 3 := by nlinarith
  subst hp_nat
  have hpow_nat : 3 ^ n = 3 ^ 1 := by exact_mod_cast (by simpa using hpn_eq : (3 : ℚ) ^ n = 3 ^ 1)
  exact ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3) hpow_nat⟩

end OddPrimePowerRatio

/-! ### Nilpotent Sylow Product Decomposition -/

section NilpotentSylow

/-- Every finite $p$-group satisfies $\psi'(P) \le 1$. -/
theorem IsPGroup.normalizedElementOrderSum_le_one {P : Type*} [Group P] [Finite P]
    {p : ℕ} (hp : p.Prime) (hP : IsPGroup p P) : Group.normalizedElementOrderSum P ≤ 1 := by
  by_cases hcyc : IsCyclic P; · exact (IsCyclic.normalizedElementOrderSum_eq_one P).le
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hP
  have hn2 : 2 ≤ n := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n ≤ 1) with rfl | rfl
    · have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp (by simp [hn])
      exact hcyc isCyclic_of_subsingleton
    · exact hcyc (isCyclic_of_prime_card (by simpa using hn))
  have hord_le : ∀ x : P, orderOf x ≤ p ^ (n - 1) := fun x ↦ by
    obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp (hn ▸ orderOf_dvd_natCard x)
    have hk_ne : k ≠ n := fun hkn ↦
      hcyc ((isCyclic_iff_exists_orderOf_eq_natCard).mpr ⟨x, by rw [hk, hkn, hn]⟩)
    rw [hk]; exact Nat.pow_le_pow_right hp.pos (by omega)
  let _ := Fintype.ofFinite P
  have hsum_le : Monoid.elementOrderSum P ≤ 1 + (p ^ n - 1) * p ^ (n - 1) := by
    classical
    rw [Monoid.elementOrderSum_eq_sum,
      ← Finset.add_sum_erase Finset.univ (fun x : P ↦ orderOf x) (Finset.mem_univ (1 : P)),
      orderOf_one]
    refine Nat.add_le_add_left ((Finset.sum_le_sum fun x _ ↦ hord_le x).trans_eq ?_) 1
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ← Nat.card_eq_fintype_card, hn]
  have hpsi_le : Monoid.elementOrderSum P ≤ Nat.cyclicElementOrderSum (Nat.card P) := by
    rw [hn]
    have hmul : (p + 1) * (1 + (p ^ n - 1) * p ^ (n - 1)) ≤
        (p + 1) * Nat.cyclicElementOrderSum (p ^ n) := by
      rw [hp.add_one_mul_cyclicElementOrderSum_pow n]
      have hpn_pos : 1 ≤ p ^ n := Nat.one_le_pow n p hp.pos
      have hp2 : 2 ≤ p := hp.two_le; have hpm_ge : p ≤ p ^ (n - 1) := Nat.le_self_pow (by omega) p
      zify [hpn_pos]; set q : ℤ := (p : ℤ) ^ (n - 1)
      rw [(by dsimp [q]; rw [← pow_succ', (by omega : n - 1 + 1 = n)] : (p : ℤ) ^ n = p * q),
        (by rw [(by omega : 2 * n + 1 = 2 * (n - 1) + 3), pow_add, pow_mul']; dsimp [q]; ring :
          (p : ℤ) ^ (2 * n + 1) = (p : ℤ) ^ 3 * q ^ 2)]
      have hp2Z : (2 : ℤ) ≤ p := by exact_mod_cast hp2
      have hqZ : (p : ℤ) ≤ q := by dsimp [q]; exact_mod_cast hpm_ge
      have hcub : (2 : ℤ) ≤ (p : ℤ) ^ 3 - (p : ℤ) ^ 2 - (p : ℤ) := by nlinarith
      nlinarith
    exact Nat.le_of_mul_le_mul_left (le_trans (Nat.mul_le_mul_left (p + 1) hsum_le) hmul)
      (Nat.succ_pos p)
  rw [Group.normalizedElementOrderSum_def]
  exact (div_le_one (Nat.cast_pos.mpr (Nat.cyclicElementOrderSum_pos Nat.card_pos))).mpr
    (Nat.cast_le.mpr hpsi_le)

/-- Canonical direct-product isomorphism between a chosen family of Sylow subgroups of a finite
nilpotent group $G$ and $G$. -/
noncomputable def Group.IsNilpotent.sylowChoiceDirectProductEquiv {G : Type*} [Group G]
    [Finite G] [Group.IsNilpotent G] (P : (p : (Nat.card G).primeFactors) → Sylow p.val G) :
    (∀ p : (Nat.card G).primeFactors, (P p : Subgroup G)) ≃* G :=
  let _ (p : (Nat.card G).primeFactors) : Fact p.val.Prime :=
      ⟨Nat.prime_of_mem_primeFactors p.property⟩
  let _ (p : (Nat.card G).primeFactors) : Unique (Sylow p.val G) :=
    Sylow.unique_of_normal (P p) inferInstance
  (MulEquiv.piCongrRight fun p ↦
    (MulEquiv.subgroupCongr
      (congrArg (fun Q : Sylow p.val G ↦ (Q : Subgroup G)) (Unique.eq_default (P p)))).trans
      (MulEquiv.piUnique (fun Q : Sylow p.val G ↦ (Q : Subgroup G))).symm).trans
    (Sylow.directProductOfNormal fun _ ↦ inferInstance)

/-- For every finite nilpotent group $G$ and Sylow choice $P$,
$\psi'(G) = \prod_{p \mid |G|} \psi'(P_p)$. -/
theorem Group.IsNilpotent.normalizedElementOrderSum_eq_prod_sylow {G : Type*} [Group G]
    [Finite G] [Group.IsNilpotent G] (P : (p : (Nat.card G).primeFactors) → Sylow p.val G) :
    Group.normalizedElementOrderSum G =
      ∏ p : (Nat.card G).primeFactors, Group.normalizedElementOrderSum (P p : Subgroup G) := by
  rw [← Group.normalizedElementOrderSum_congr (Group.IsNilpotent.sylowChoiceDirectProductEquiv P)]
  refine Group.normalizedElementOrderSum_pi_of_pairwise_coprime fun p q hpq ↦ ?_
  have : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.property⟩
  exact IsPGroup.coprime_card_of_ne p.val q.val (fun h ↦ hpq (Subtype.ext h)) _ _
    (P p).isPGroup (P q).isPGroup

/-- For finite nilpotent $G$ and Sylow $p$-subgroup $P \le G$, $\psi'(G) \le \psi'(P)$. -/
theorem Group.IsNilpotent.normalizedElementOrderSum_le_sylow {G : Type*} [Group G]
    [Finite G] [Group.IsNilpotent G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    Group.normalizedElementOrderSum G ≤ Group.normalizedElementOrderSum P := by
  classical
  let Q : (q : (Nat.card G).primeFactors) → Sylow q.val G := fun q ↦ by
    have : Fact q.val.Prime := ⟨Nat.prime_of_mem_primeFactors q.property⟩; exact default
  have hprod_le_one : ∀ s : Finset (Nat.card G).primeFactors,
      ∏ r ∈ s, Group.normalizedElementOrderSum (Q r : Subgroup G) ≤ 1 := fun s ↦
    Finset.prod_le_one₀ (fun r _ ↦ (Group.normalizedElementOrderSum_pos _).le) fun r _ ↦
      IsPGroup.normalizedElementOrderSum_le_one (Nat.prime_of_mem_primeFactors r.property)
          (Q r).isPGroup
  by_cases hp : p ∈ (Nat.card G).primeFactors
  · let p₀ : (Nat.card G).primeFactors := ⟨p, hp⟩
    rw [Group.IsNilpotent.normalizedElementOrderSum_eq_prod_sylow Q,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
      Group.normalizedElementOrderSum_congr ((Q p₀).equiv P)]
    exact (mul_le_mul_of_nonneg_left (hprod_le_one _)
      (Group.normalizedElementOrderSum_pos P).le).trans_eq (mul_one _)
  · have hndvd : ¬ p ∣ Nat.card G := fun hdvd ↦
      hp (Nat.mem_primeFactors.mpr ⟨Fact.out, hdvd, Nat.card_pos.ne'⟩)
    have hcard1 : Nat.card P = 1 := by
      rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
    have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp hcard1.le
    rw [Group.IsNilpotent.normalizedElementOrderSum_eq_prod_sylow Q,
      IsCyclic.normalizedElementOrderSum_eq_one P]
    exact hprod_le_one Finset.univ

end NilpotentSylow

/-! ### Coprime Subgroup Splitting and Cyclic Proper-Subgroup Ratio Bounds -/

section CoprimeSubgroupsAndCyclicBounds

/-- For finite groups $A, B$ of coprime orders and any $L \le A \times B$,
$\psi(L) = \psi(\pi_1(L)) \cdot \psi(\pi_2(L))$. -/
theorem Monoid.elementOrderSum_subgroup_prod_of_coprime {A B : Type*} [Group A] [Group B]
    [Finite A] [Finite B] (hcop : (Nat.card A).Coprime (Nat.card B)) (L : Subgroup (A × B)) :
    Monoid.elementOrderSum L =
      Monoid.elementOrderSum (L.map (MonoidHom.fst A B)) *
        Monoid.elementOrderSum (L.map (MonoidHom.snd A B)) := by
  let e : L ≃* (L.map (MonoidHom.fst A B)) × (L.map (MonoidHom.snd A B)) :=
    (MulEquiv.subgroupCongr
      ((areCoprimeMulTorsion_of_natCoprime_card hcop).eq_prod_map L)).trans (Subgroup.prodEquiv _ _)
  rw [Monoid.elementOrderSum_congr e, Monoid.elementOrderSum_prod_of_coprime
    ((hcop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card _)).coprime_dvd_right
      (Subgroup.card_subgroup_dvd_card _))]

private lemma prime_coprime_div_ordProj {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    p.Coprime (n / p ^ n.factorization p) :=
  hp.coprime_iff_not_dvd.mpr fun hdiv ↦ by
    have hpow : p ^ (n.factorization p + 1) ∣ n := by
      rw [pow_succ]; conv_rhs => rw [← Nat.mul_div_cancel' (Nat.ordProj_dvd n p)]
      exact Nat.mul_dvd_mul_left _ hdiv
    have := (hp.pow_dvd_iff_le_factorization hn).mp hpow; omega

/-- For every finite cyclic group $H$ of odd order and proper subgroup $K < \top$,
$7 \psi(K) \le \psi(C_{|H|})$. -/
theorem Monoid.seven_mul_elementOrderSum_subgroup_le_of_isCyclic_odd_card {H : Type*} [Group H]
    [Finite H] [IsCyclic H] (hodd : Odd (Nat.card H)) {K : Subgroup H} (hK : K < ⊤) :
    7 * Monoid.elementOrderSum K ≤ Nat.cyclicElementOrderSum (Nat.card H) := by
  have hK_dvd : Nat.card K ∣ Nat.card H := Subgroup.card_subgroup_dvd_card K
  have hK_lt : Nat.card K < Nat.card H := lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos hK_dvd)
    fun heq ↦ hK.ne (Subgroup.eq_top_of_card_eq K heq)
  set n := Nat.card H; set m := Nat.card K; have hm_pos : 0 < m := Nat.card_pos
  have hq_gt : 1 < n / m := (Nat.lt_div_iff_mul_lt' hK_dvd 1).mpr (by omega)
  let p := (n / m).minFac; have hp : p.Prime := Nat.minFac_prime hq_gt.ne'
  have hp_dvd_q : p ∣ n / m := Nat.minFac_dvd (n / m)
  have hp3 : 3 ≤ p := by
    have := hp.two_le; have hp_ne2 : p ≠ 2 := fun h2 ↦ (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (h2 ▸ dvd_trans hp_dvd_q (Nat.div_dvd_of_dvd hK_dvd)))
    omega
  set a := n.factorization p; set b := m.factorization p
  have hn_ne : n ≠ 0 := Nat.card_pos.ne'; have hm_ne : m ≠ 0 := hm_pos.ne'
  have hb_lt_a : b < a := by
    have hfac_mul : n.factorization p = m.factorization p + (n / m).factorization p := by
      conv_lhs => rw [← Nat.mul_div_cancel' hK_dvd]
      rw [Nat.factorization_mul hm_ne (by omega : n / m ≠ 0), add_apply]
    have hq_fac : 0 < (n / m).factorization p := hp.factorization_pos_of_dvd (by omega) hp_dvd_q
    omega
  have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p; have hpb_dvd : p ^ b ∣ m := Nat.ordProj_dvd m p
  have hs_dvd_r : m / p ^ b ∣ n / p ^ a :=
    ((prime_coprime_div_ordProj hm_ne hp).pow_left a).symm.dvd_of_dvd_mul_left
      (by rw [Nat.mul_div_cancel' hpa_dvd]; exact dvd_trans (Nat.div_dvd_of_dvd hpb_dvd) hK_dvd)
  have hseven_pow : 7 * Nat.cyclicElementOrderSum (p ^ b) ≤ Nat.cyclicElementOrderSum (p ^ a) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos p)
    rw [← mul_assoc, mul_comm (p + 1) 7, mul_assoc,
      hp.add_one_mul_cyclicElementOrderSum_pow b, hp.add_one_mul_cyclicElementOrderSum_pow a]
    have hpow_ge : p ^ (2 * b + 1) ≥ 3 := le_trans hp3 (Nat.le_self_pow (by omega) p)
    have hpow_step : p ^ (2 * b + 1) * 9 ≤ p ^ (2 * a + 1) := calc
      p ^ (2 * b + 1) * 9 ≤ p ^ (2 * b + 1) * p ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = p ^ (2 * b + 3) := by rw [← pow_add]
      _ ≤ p ^ (2 * a + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  rw [IsCyclic.elementOrderSum_eq K]
  change 7 * Nat.cyclicElementOrderSum m ≤ Nat.cyclicElementOrderSum n
  rw [← Nat.mul_div_cancel' hpb_dvd, ← Nat.mul_div_cancel' hpa_dvd,
    ((prime_coprime_div_ordProj hm_ne hp).pow_left b).cyclicElementOrderSum_mul,
    ((prime_coprime_div_ordProj hn_ne hp).pow_left a).cyclicElementOrderSum_mul, ← mul_assoc]
  exact Nat.mul_le_mul hseven_pow (Nat.cyclicElementOrderSum_mono_dvd hs_dvd_r
    (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hpa_dvd) (pow_pos hp.pos a)))

/-- For cyclic $H$ of order $2^a$ ($a \ge 1$) and $K < \top$,
$\psi(K) / \psi(C_{2^a}) \le (2^{2 a - 1} + 1) / (2^{2 a + 1} + 1)$. -/
theorem Monoid.elementOrderSum_subgroup_div_le_of_isCyclic_card_eq_two_pow {H : Type*} [Group H]
    [IsCyclic H] {a : ℕ} (ha : 1 ≤ a) (hcard : Nat.card H = 2 ^ a) {K : Subgroup H}
    (hK : K < ⊤) :
    (Monoid.elementOrderSum K : ℚ) / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) ≤
      ((2 ^ (2 * a - 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * a + 1) + 1 : ℕ) : ℚ) := by
  have : Finite H := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero a two_ne_zero))
  have hK_lt : Nat.card K < 2 ^ a := hcard ▸
    lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card K))
      fun heq ↦ hK.ne (Subgroup.eq_top_of_card_eq K heq)
  obtain ⟨b, hb_le, hb_eq⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp (hcard ▸ Subgroup.card_subgroup_dvd_card K)
  have hK_le : Monoid.elementOrderSum K ≤ Nat.cyclicElementOrderSum (2 ^ (a - 1)) := by
    rw [IsCyclic.elementOrderSum_eq K, hb_eq]
    exact Nat.cyclicElementOrderSum_mono_dvd
      (Nat.pow_dvd_pow 2 (by have : b ≠ a := fun hba ↦ hK_lt.ne (by rw [hb_eq, hba]); omega))
      (pow_pos two_pos _)
  have hratio :
      (Nat.cyclicElementOrderSum (2 ^ (a - 1)) : ℚ) / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) =
        ((2 ^ (2 * a - 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * a + 1) + 1 : ℕ) : ℚ) := by
    rw [Nat.prime_two.cast_cyclicElementOrderSum_pow (a - 1),
      Nat.prime_two.cast_cyclicElementOrderSum_pow a, (by omega : 2 * (a - 1) + 1 = 2 * a - 1)]
    push_cast; field_simp
  rw [← hratio]; exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hK_le) (Nat.cast_nonneg _)

/-- For every $a \ge 1$, $(2^{2 a - 1} + 1) / (2^{2 a + 1} + 1) \le 1 / 3$. -/
theorem Nat.two_pow_sub_one_add_one_div_le_one_div_three {a : ℕ} (ha : 1 ≤ a) :
    ((2 ^ (2 * a - 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * a + 1) + 1 : ℕ) : ℚ) ≤ 1 / 3 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℚ) < 3)]
  have hpow : 2 ^ (2 * a + 1) = 4 * 2 ^ (2 * a - 1) := by
    rw [(by omega : 2 * a + 1 = (2 * a - 1) + 2), pow_add]; ring
  have hge2 : 2 ≤ 2 ^ (2 * a - 1) := Nat.le_self_pow (by omega) 2
  exact_mod_cast (by omega : (2 ^ (2 * a - 1) + 1) * 3 ≤ 1 * (2 ^ (2 * a + 1) + 1))

/-- For every $a \ge 1$, $1 / 7 < (2^{2 a - 1} + 1) / (2^{2 a + 1} + 1)$. -/
theorem Nat.one_div_seven_lt_two_pow_sub_one_add_one_div {a : ℕ} (ha : 1 ≤ a) :
    (1 : ℚ) / 7 < ((2 ^ (2 * a - 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * a + 1) + 1 : ℕ) : ℚ) := by
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 7) (by positivity)]
  have hpow : 2 ^ (2 * a + 1) = 4 * 2 ^ (2 * a - 1) := by
    rw [(by omega : 2 * a + 1 = (2 * a - 1) + 2), pow_add]; ring
  exact_mod_cast (by omega : 1 * (2 ^ (2 * a + 1) + 1) < (2 ^ (2 * a - 1) + 1) * 7)

/-- For cyclic $H$ of order $2^a$ ($a \ge 1$) and $K < \top$,
$\psi(K) / \psi(C_{2^a}) \le 1 / 3$. -/
theorem Monoid.elementOrderSum_subgroup_div_le_one_div_three_of_isCyclic_card_eq_two_pow
    {H : Type*} [Group H] [IsCyclic H] {a : ℕ} (ha : 1 ≤ a) (hcard : Nat.card H = 2 ^ a)
    {K : Subgroup H} (hK : K < ⊤) :
    (Monoid.elementOrderSum K : ℚ) / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) ≤ 1 / 3 :=
  (Monoid.elementOrderSum_subgroup_div_le_of_isCyclic_card_eq_two_pow ha hcard hK).trans
    (Nat.two_pow_sub_one_add_one_div_le_one_div_three ha)

/-- For cyclic $H$ of order $2^a$ ($a \ge 1$) and $K < \top$,
$\psi(K) / \psi(C_{2^a}) = 1 / 3$ holds iff $a = 1$ and $K = \bot$. -/
theorem Monoid.elementOrderSum_subgroup_div_eq_one_div_three_iff_of_isCyclic_card_eq_two_pow
    {H : Type*} [Group H] [IsCyclic H] {a : ℕ} (ha : 1 ≤ a) (hcard : Nat.card H = 2 ^ a)
    {K : Subgroup H} (hK : K < ⊤) :
    (Monoid.elementOrderSum K : ℚ) / (Nat.cyclicElementOrderSum (2 ^ a) : ℚ) = 1 / 3 ↔
      a = 1 ∧ K = ⊥ := by
  refine ⟨fun heq ↦ ?_, fun ⟨ha1, hKbot⟩ ↦ by
    subst ha1; subst hKbot
    rw [Monoid.elementOrderSum_bot, Nat.prime_two.cast_cyclicElementOrderSum_pow 1]; norm_num⟩
  have : Finite H := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero a two_ne_zero))
  have hmid : ((2 ^ (2 * a - 1) + 1 : ℕ) : ℚ) / ((2 ^ (2 * a + 1) + 1 : ℕ) : ℚ) = 1 / 3 :=
    le_antisymm (Nat.two_pow_sub_one_add_one_div_le_one_div_three ha)
      (heq ▸ Monoid.elementOrderSum_subgroup_div_le_of_isCyclic_card_eq_two_pow ha hcard hK)
  rw [div_eq_div_iff (by positivity) (by norm_num : (3 : ℚ) ≠ 0)] at hmid
  have hnat : (2 ^ (2 * a - 1) + 1) * 3 = 1 * (2 ^ (2 * a + 1) + 1) := by exact_mod_cast hmid
  have hpow : 2 ^ (2 * a + 1) = 4 * 2 ^ (2 * a - 1) := by
    rw [(by omega : 2 * a + 1 = (2 * a - 1) + 2), pow_add]; ring
  have ha1 : a = 1 := by
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (by omega : 2 ^ (2 * a - 1) = 2 ^ 1)
    omega
  subst ha1
  have hK_lt : Nat.card K < 2 := (by simpa using hcard : Nat.card H = 2) ▸
    lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card K))
      fun heq_card ↦ hK.ne (Subgroup.eq_top_of_card_eq K heq_card)
  exact ⟨rfl, (Subgroup.eq_bot_iff_card K).mpr (by have := Nat.card_pos (α := K); omega)⟩

end CoprimeSubgroupsAndCyclicBounds

/-! ### Non-Vacuity `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Concrete evaluation $\psi(C_2) = 3$. -/
@[simp, grind =]
theorem Nat.cyclicElementOrderSum_two : Nat.cyclicElementOrderSum 2 = 3 := by
  simpa using Nat.prime_two.cyclicElementOrderSum_pow 1

/-- Concrete evaluation $\psi(C_3) = 7$. -/
@[simp, grind =]
theorem Nat.cyclicElementOrderSum_three : Nat.cyclicElementOrderSum 3 = 7 := by
  simpa using Nat.prime_three.cyclicElementOrderSum_pow 1

/-- Concrete evaluation $\psi(C_6) = 21$. -/
@[simp, grind =]
theorem Nat.cyclicElementOrderSum_six : Nat.cyclicElementOrderSum 6 = 21 := by
  simpa using (by decide : (2 : ℕ).Coprime 3).cyclicElementOrderSum_mul

/-- Concrete `[Nontrivial]` witness: $\psi'(C_2) = 1$. -/
theorem Group.normalizedElementOrderSum_multiplicative_zmod_two :
    Group.normalizedElementOrderSum (Multiplicative (ZMod 2)) = 1 :=
  Group.normalizedElementOrderSum_multiplicative_zmod 2

/-- Concrete `[Nontrivial]` non-cyclic witness: $\psi'(C_2 \times C_2) = 7 / 11$. -/
theorem Group.normalizedElementOrderSum_kleinFour :
    Group.normalizedElementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) =
      7 / 11 := by
  have hsum :
      Monoid.elementOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 7 := by
    rw [Monoid.elementOrderSum_eq_sum]
    have hord : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
        orderOf x = if x = 1 then 1 else 2 := fun x ↦ by
      split_ifs with hx
      · rw [hx, orderOf_one]
      · refine orderOf_eq_prime ?_ hx
        rcases x with ⟨a, b⟩; rw [sq]; ext
        · simp only [Prod.fst_mul, Prod.fst_one, toAdd_mul, toAdd_one]; fin_cases a <;> decide
        · simp only [Prod.snd_mul, Prod.snd_one, toAdd_mul, toAdd_one]; fin_cases b <;> decide
    simp_rw [hord]; decide
  have hcard : Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have h4 : Nat.cyclicElementOrderSum 4 = 11 := by
    simpa using Nat.prime_two.cyclicElementOrderSum_pow 2
  rw [Group.normalizedElementOrderSum_def, hsum, hcard, h4]; norm_num

end ConcreteWitnesses
