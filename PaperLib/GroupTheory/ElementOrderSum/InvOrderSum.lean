module

public import PaperLib.GroupTheory.ElementOrderSum.Basic
public import PaperLib.GroupTheory.Order.FrobeniusCount
public import Mathlib.GroupTheory.Sylow

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.Positivity

/-!
# Reciprocal Element-Order Sums in Finite Groups

Foundational theory of the sum of reciprocals of element orders
$m(M) = \sum_{x \in M} \frac{1}{\mathrm{ord}(x)} \in \mathbb{Q}$ of a finite monoid $M$ and the
cyclic reciprocal sum $m(C_n)$, together with the five structural inequalities of Azad, Khosravi,
and Rashidi (2023):

1. **Core API and subgroup monotonicity**: `Monoid.invOrderSum`, `Nat.cyclicInvOrderSum`,
   isomorphism invariance, strict positivity on finite monoids, bounds $1 \le m(M) \le |M|$ (strict
   for nontrivial finite left-cancellative monoids), and strict subgroup monotonicity
   $m(H) \le m(K)$ with equality iff $H = K$.
2. **Prime-power formula and direct-product inequality**: $m(C_{p^n}) = 1 + n (p - 1) / p$ for
   prime $p$, the supermultiplicative inequality $m(G) m(H) \le m(G \times H)$ with equality iff
   $\gcd(|G|, |H|) = 1$, and indexed coprime product multiplicativity.
3. **Normal quotient inequality**: $m(G / N) \le m(G)$ for any $N \unlhd G$, with equality iff
   $N = \bot$.
4. **Cyclic normal Sylow inequality**: for a cyclic normal Sylow $p$-subgroup $P \unlhd G$,
   each coset $x P$ satisfies $m(P) / \mathrm{ord}(P x) \le \sum_{a \in P} 1 / \mathrm{ord}(x a)$
   with equality iff $x \in C_G(P)$, yielding $m(P) m(G / P) \le m(G)$ with equality iff
   $P \le Z(G)$.
5. **Cyclic minimization theorem**: via the Frobenius--Euler identity
   $m(G) = \sum_{d \mid |G|} \frac{\varphi(|G| / d)}{|G|} |S_d(G)|$ and Frobenius's divisibility
   theorem $d \mid |S_d(G)|$, every finite group satisfies $m(C_{|G|}) \le m(G)$, with equality
   iff $G$ is cyclic.

## Main declarations

* `Monoid.invOrderSum`, `Nat.cyclicInvOrderSum`: reciprocal element-order sums.
* `Monoid.invOrderSum_subgroup_le`, `Monoid.invOrderSum_subgroup_eq_iff`: subgroup monotonicity.
* `Monoid.invOrderSum_mul_le_prod`, `Monoid.invOrderSum_prod_eq_iff_coprime`,
  `Monoid.invOrderSum_prod_of_coprime`, `Nat.Coprime.cyclicInvOrderSum_mul`: direct-product
  inequality and coprime multiplicativity.
* `Group.invOrderSum_quotient_le`, `Group.invOrderSum_quotient_eq_iff`: normal quotient
  inequality.
* `Sylow.invOrderSum_coset_le`, `Sylow.invOrderSum_coset_eq_iff_mem_centralizer`,
  `Sylow.invOrderSum_mul_quotient_le`, `Sylow.invOrderSum_mul_quotient_eq_iff_le_center`:
  cyclic normal Sylow coset and quotient inequalities.
* `Group.invOrderSum_eq_sum_divisors_natCard_powSolSet`, `Group.cyclicInvOrderSum_le_invOrderSum`,
  `Group.cyclicInvOrderSum_eq_invOrderSum_iff`: Azad--Khosravi--Rashidi cyclic minimization.
* `Group.invOrderSum_perm_fin_three`, `Group.invOrderSum_kleinFour`: concrete `[Nontrivial]`
  witnesses.

## References

* Iulia Cătălina Pleşca, Marius Tărnăuceanu, *Finite groups with integer harmonic mean of
  element orders*, arXiv:2310.00181 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### Core Definitions and Subgroup Monotonicity -/

section CoreDefinitions

/-- The reciprocal element-order sum $m(M) = \sum_{x \in M} \frac{1}{\mathrm{ord}(x)} \in
\mathbb{Q}$ of a finite monoid $M$, equal to $0$ on all infinite monoids. -/
@[expose] noncomputable def Monoid.invOrderSum (M : Type*) [Monoid M] : ℚ :=
  @dite ℚ (Finite M) (Classical.propDecidable (Finite M))
    (fun _ ↦ let _ := Fintype.ofFinite M; ∑ x : M, (1 : ℚ) / (orderOf x : ℚ)) (fun _ ↦ 0)

/-- Definitional formula for `Monoid.invOrderSum`. -/
lemma Monoid.invOrderSum_def (M : Type*) [Monoid M] :
    Monoid.invOrderSum M =
      @dite ℚ (Finite M) (Classical.propDecidable (Finite M))
        (fun _ ↦ let _ := Fintype.ofFinite M; ∑ x : M, (1 : ℚ) / (orderOf x : ℚ))
        (fun _ ↦ 0) := rfl

/-- For a `Fintype` monoid $M$, `Monoid.invOrderSum M = ∑ x : M, (1 : ℚ) / (orderOf x : ℚ)`. -/
theorem Monoid.invOrderSum_eq_sum (M : Type*) [Monoid M] [Fintype M] :
    Monoid.invOrderSum M = ∑ x : M, (1 : ℚ) / (orderOf x : ℚ) := by
  rw [Monoid.invOrderSum_def]; split_ifs with h; · convert rfl
  · exact (h inferInstance).elim

/-- On any infinite monoid $M$, `Monoid.invOrderSum M = 0`. -/
@[simp, grind =]
theorem Monoid.invOrderSum_of_infinite (M : Type*) [Monoid M] [Infinite M] :
    Monoid.invOrderSum M = 0 := by
  rw [Monoid.invOrderSum_def]; split_ifs with h; · exact (not_finite M).elim
  · rfl

/-- Isomorphic monoids have equal reciprocal element-order sums. -/
theorem Monoid.invOrderSum_congr {M N : Type*} [Monoid M] [Monoid N] (e : M ≃* N) :
    Monoid.invOrderSum M = Monoid.invOrderSum N := by
  by_cases hM : Finite M
  · have : Finite N := Finite.of_equiv M e.toEquiv
    let _ := Fintype.ofFinite M; let _ := Fintype.ofFinite N
    rw [Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum]
    exact Fintype.sum_equiv e.toEquiv _ _ fun x ↦
      congrArg (fun k : ℕ ↦ (1 : ℚ) / (k : ℚ)) (e.orderOf_eq x).symm
  · have : Infinite M := not_finite_iff_infinite.mp hM
    have : Infinite N := (Equiv.infinite_iff e.toEquiv).mp inferInstance
    simp

/-- Every finite monoid satisfies $1 \le m(M)$. -/
theorem Monoid.one_le_invOrderSum (M : Type*) [Monoid M] [Finite M] :
    1 ≤ Monoid.invOrderSum M := by
  classical
  let _ := Fintype.ofFinite M
  rw [Monoid.invOrderSum_eq_sum]
  calc (1 : ℚ) = (1 : ℚ) / (orderOf (1 : M) : ℚ) := by simp
    _ ≤ ∑ x : M, (1 : ℚ) / (orderOf x : ℚ) :=
      Finset.single_le_sum (f := fun x : M ↦ (1 : ℚ) / (orderOf x : ℚ))
        (fun _ _ ↦ by positivity) (Finset.mem_univ (1 : M))

/-- Every finite monoid has positive reciprocal element-order sum. -/
theorem Monoid.invOrderSum_pos (M : Type*) [Monoid M] [Finite M] :
    0 < Monoid.invOrderSum M :=
  lt_of_lt_of_le zero_lt_one (Monoid.one_le_invOrderSum M)

/-- Every nontrivial finite left-cancellative monoid satisfies $1 < m(M)$. -/
theorem Monoid.one_lt_invOrderSum (M : Type*) [LeftCancelMonoid M] [Finite M] [Nontrivial M] :
    1 < Monoid.invOrderSum M := by
  classical
  let _ := Fintype.ofFinite M
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  have hxpos : (0 : ℚ) < (1 : ℚ) / (orderOf x : ℚ) := by
    have := orderOf_pos x
    positivity
  rw [Monoid.invOrderSum_eq_sum,
    ← Finset.add_sum_erase Finset.univ (fun y : M ↦ (1 : ℚ) / (orderOf y : ℚ))
      (Finset.mem_univ (1 : M)),
    orderOf_one, Nat.cast_one, div_one]
  have hx_le : (1 : ℚ) / (orderOf x : ℚ) ≤
      ∑ y ∈ Finset.univ.erase (1 : M), (1 : ℚ) / (orderOf y : ℚ) :=
    Finset.single_le_sum (f := fun y : M ↦ (1 : ℚ) / (orderOf y : ℚ))
      (fun _ _ ↦ by positivity) (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
  linarith

/-- For any finite left-cancellative monoid $M$, $m(M) \le |M|$. -/
theorem Monoid.invOrderSum_le_card (M : Type*) [LeftCancelMonoid M] [Finite M] :
    Monoid.invOrderSum M ≤ Nat.card M := by
  let _ := Fintype.ofFinite M
  rw [Monoid.invOrderSum_eq_sum, Nat.card_eq_fintype_card]
  simpa using Finset.sum_le_sum (f := fun x : M ↦ (1 : ℚ) / (orderOf x : ℚ))
    (g := fun _ : M ↦ (1 : ℚ)) (s := Finset.univ) fun x _ ↦ by
      have hx : (1 : ℚ) ≤ (orderOf x : ℚ) := by exact_mod_cast orderOf_pos x
      exact div_le_one_of_le₀ hx (by positivity)

/-- For any nontrivial finite left-cancellative monoid $M$, $m(M) < |M|$. -/
theorem Monoid.invOrderSum_lt_card (M : Type*) [LeftCancelMonoid M] [Finite M] [Nontrivial M] :
    Monoid.invOrderSum M < Nat.card M := by
  let _ := Fintype.ofFinite M
  obtain ⟨x, hx⟩ := exists_ne (1 : M)
  have hx2 : 1 < orderOf x :=
    lt_of_le_of_ne (orderOf_pos x) (Ne.symm (mt orderOf_eq_one_iff.mp hx))
  have hxlt : (1 : ℚ) / (orderOf x : ℚ) < 1 :=
    (div_lt_one (by positivity : (0 : ℚ) < (orderOf x : ℚ))).mpr (by exact_mod_cast hx2)
  rw [Monoid.invOrderSum_eq_sum, Nat.card_eq_fintype_card]
  simpa using Finset.sum_lt_sum (f := fun y : M ↦ (1 : ℚ) / (orderOf y : ℚ))
    (g := fun _ : M ↦ (1 : ℚ)) (s := Finset.univ)
    (fun y _ ↦ div_le_one_of_le₀ (by exact_mod_cast orderOf_pos y) (by positivity))
    ⟨x, Finset.mem_univ x, hxlt⟩

/-- The trivial subgroup has reciprocal element-order sum equal to $1$. -/
@[simp, grind =]
theorem Monoid.invOrderSum_bot (G : Type*) [Group G] :
    Monoid.invOrderSum (⊥ : Subgroup G) = 1 := by
  rw [Monoid.invOrderSum_eq_sum, Finset.univ_unique, Finset.sum_singleton,
    Subsingleton.elim (default : (⊥ : Subgroup G)) 1, orderOf_one, Nat.cast_one, div_one]

/-- An injective monoid homomorphism between finite monoids satisfies $m(M) \le m(N)$. -/
theorem Monoid.invOrderSum_le_of_injective {M N : Type*} [Monoid M] [Monoid N]
    [Finite M] [Finite N] (f : M →* N) (hf : Function.Injective f) :
    Monoid.invOrderSum M ≤ Monoid.invOrderSum N := by
  classical
  let _ := Fintype.ofFinite M; let _ := Fintype.ofFinite N
  rw [Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum]
  calc ∑ x : M, (1 : ℚ) / (orderOf x : ℚ)
      = ∑ x : M, (1 : ℚ) / (orderOf (f x) : ℚ) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [orderOf_injective f hf x]
    _ = ∑ y ∈ Finset.univ.image f, (1 : ℚ) / (orderOf y : ℚ) :=
        (Finset.sum_image (f := fun y : N ↦ (1 : ℚ) / (orderOf y : ℚ))
          fun _ _ _ _ h ↦ hf h).symm
    _ ≤ ∑ y : N, (1 : ℚ) / (orderOf y : ℚ) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity

/-- Monotonicity of `Monoid.invOrderSum` along subgroup inclusion in a finite group. -/
theorem Monoid.invOrderSum_subgroup_le {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) : Monoid.invOrderSum H ≤ Monoid.invOrderSum K :=
  Monoid.invOrderSum_le_of_injective (Subgroup.inclusion hHK) (Subgroup.inclusion_injective hHK)

/-- Strict monotonicity of `Monoid.invOrderSum` along proper subgroup inclusion in a finite
group. -/
theorem Monoid.invOrderSum_subgroup_lt_of_lt {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H < K) : Monoid.invOrderSum H < Monoid.invOrderSum K := by
  classical
  let _ := Fintype.ofFinite H; let _ := Fintype.ofFinite K
  obtain ⟨x, hxK, hxH⟩ := exists_mem_notMem_of_lt hHK
  let f : H →* K := Subgroup.inclusion hHK.le
  have hf : Function.Injective f := Subgroup.inclusion_injective hHK.le
  rw [Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum]
  have heq : ∑ y : H, (1 : ℚ) / (orderOf y : ℚ) =
      ∑ z ∈ Finset.univ.image f, (1 : ℚ) / (orderOf z : ℚ) := by
    rw [Finset.sum_image (f := fun z : K ↦ (1 : ℚ) / (orderOf z : ℚ)) fun _ _ _ _ h ↦ hf h]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [orderOf_injective f hf y]
  have hx_not_mem : (⟨x, hxK⟩ : K) ∉ Finset.univ.image f := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro y hy
    have hval : (y : G) = x := congrArg Subtype.val hy
    exact hxH (hval ▸ y.property)
  have hsub : Finset.univ.image f ⊆ Finset.univ.erase (⟨x, hxK⟩ : K) :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, hx_not_mem⟩
  have hx_pos : (0 : ℚ) < (1 : ℚ) / (orderOf (⟨x, hxK⟩ : K) : ℚ) := by
    have := orderOf_pos (⟨x, hxK⟩ : K); positivity
  rw [heq, ← Finset.add_sum_erase Finset.univ (fun z : K ↦ (1 : ℚ) / (orderOf z : ℚ))
    (Finset.mem_univ ⟨x, hxK⟩)]
  have hle : ∑ z ∈ Finset.univ.image f, (1 : ℚ) / (orderOf z : ℚ) ≤
      ∑ z ∈ Finset.univ.erase (⟨x, hxK⟩ : K), (1 : ℚ) / (orderOf z : ℚ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  linarith

/-- For subgroups $H \le K$ of a finite group $G$, $m(H) = m(K)$ if and only if $H = K$. -/
theorem Monoid.invOrderSum_subgroup_eq_iff {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hHK : H ≤ K) :
    Monoid.invOrderSum H = Monoid.invOrderSum K ↔ H = K :=
  ⟨fun heq ↦ eq_of_le_of_not_lt hHK fun hlt ↦ (Monoid.invOrderSum_subgroup_lt_of_lt hlt).ne heq,
    fun heq ↦ heq ▸ rfl⟩

/-- For a subgroup $H \le G$ of a finite group $G$, $m(H) = m(G)$ if and only if $H = \top$. -/
theorem Monoid.invOrderSum_subgroup_eq_self_iff {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) :
    Monoid.invOrderSum H = Monoid.invOrderSum G ↔ H = ⊤ := by
  have htop := Monoid.invOrderSum_congr (Subgroup.topEquiv (G := G))
  rw [← htop]
  exact Monoid.invOrderSum_subgroup_eq_iff (le_top : H ≤ ⊤)

/-- The cyclic reciprocal element-order sum
$m(C_n) = m(\mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z}))$ (equal to $0$ at $n = 0$). -/
@[expose] noncomputable def Nat.cyclicInvOrderSum (n : ℕ) : ℚ :=
  Monoid.invOrderSum (Multiplicative (ZMod n))

/-- Definitional formula for `Nat.cyclicInvOrderSum`. -/
lemma Nat.cyclicInvOrderSum_def (n : ℕ) :
    Nat.cyclicInvOrderSum n = Monoid.invOrderSum (Multiplicative (ZMod n)) := rfl

/-- `Nat.cyclicInvOrderSum 0 = 0` since `Multiplicative (ZMod 0)` is infinite. -/
@[simp, grind =]
theorem Nat.cyclicInvOrderSum_zero : Nat.cyclicInvOrderSum 0 = 0 :=
  Monoid.invOrderSum_of_infinite (Multiplicative (ZMod 0))

/-- `Nat.cyclicInvOrderSum 1 = 1`. -/
@[simp, grind =]
theorem Nat.cyclicInvOrderSum_one : Nat.cyclicInvOrderSum 1 = 1 := by
  rw [Nat.cyclicInvOrderSum_def, Monoid.invOrderSum_eq_sum, Finset.univ_unique,
    Finset.sum_singleton, Subsingleton.elim (default : Multiplicative (ZMod 1)) 1, orderOf_one,
    Nat.cast_one, div_one]

/-- For every positive $n$, `0 < Nat.cyclicInvOrderSum n`. -/
theorem Nat.cyclicInvOrderSum_pos {n : ℕ} (hn : 0 < n) : 0 < Nat.cyclicInvOrderSum n :=
  have : NeZero n := ⟨hn.ne'⟩; Monoid.invOrderSum_pos (Multiplicative (ZMod n))

/-- For every cyclic group $G$, $m(G) = m(C_{|G|})$ (including the infinite case). -/
theorem IsCyclic.invOrderSum_eq (G : Type*) [Group G] [IsCyclic G] :
    Monoid.invOrderSum G = Nat.cyclicInvOrderSum (Nat.card G) :=
  (Monoid.invOrderSum_congr (zmodCyclicMulEquiv ‹IsCyclic G›)).symm

/-- For $n > 0$, $m(C_n) = \sum_{d \mid n} \frac{\varphi(d)}{d}$. -/
theorem Nat.cyclicInvOrderSum_eq_sum_divisors {n : ℕ} (hn : 0 < n) :
    Nat.cyclicInvOrderSum n = ∑ d ∈ n.divisors, (d.totient : ℚ) / (d : ℚ) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
    rw [Fintype.card_multiplicative, ZMod.card n]
  rw [Nat.cyclicInvOrderSum_def, Monoid.invOrderSum_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := fun x : Multiplicative (ZMod n) ↦ orderOf x)
      (t := n.divisors) fun x _ ↦
        Nat.mem_divisors.mpr ⟨by have h := orderOf_dvd_card (x := x); rwa [hcard] at h, hn.ne'⟩]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ Fintype.card (Multiplicative (ZMod n)) :=
    hcard.symm ▸ Nat.dvd_of_mem_divisors hd
  rw [Finset.sum_congr rfl fun _ hx ↦ by rw [(Finset.mem_filter.mp hx).2],
    Finset.sum_const, nsmul_eq_mul, IsCyclic.card_orderOf_eq_totient hd_dvd, mul_one_div]

/-- For prime $p$ and $n \in \mathbb{N}$, $m(C_{p^n}) = 1 + n \cdot \frac{p - 1}{p}$. -/
theorem Nat.Prime.cyclicInvOrderSum_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    Nat.cyclicInvOrderSum (p ^ n) = 1 + (n : ℚ) * ((p : ℚ) - 1) / (p : ℚ) := by
  rw [Nat.cyclicInvOrderSum_eq_sum_divisors (pow_pos hp.pos n), Nat.divisors_prime_pow hp,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  rw [Finset.sum_range_succ', pow_zero, Nat.totient_one, Nat.cast_one, div_one, add_comm]
  congr 1
  have hterm : ∀ k ∈ Finset.range n,
      ((p ^ (k + 1)).totient : ℚ) / ((p ^ (k + 1) : ℕ) : ℚ) = ((p : ℚ) - 1) / (p : ℚ) := by
    intro k _
    rw [Nat.totient_prime_pow hp (Nat.succ_pos k)]
    simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
      Nat.cast_pow, pow_succ]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp [hp0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_assoc']

end CoreDefinitions

/-! ### Direct Products and Coprime Multiplicativity -/

section DirectProducts

/-- For finite groups $G, H$, $m(G) m(H) \le m(G \times H)$. -/
theorem Monoid.invOrderSum_mul_le_prod {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] :
    Monoid.invOrderSum G * Monoid.invOrderSum H ≤ Monoid.invOrderSum (G × H) := by
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
  rw [Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun g _ ↦ Finset.sum_le_sum fun h _ ↦ ?_
  rw [Prod.orderOf_mk, one_div_mul_one_div, ← Nat.cast_mul]
  have hg_pos : 0 < orderOf g := orderOf_pos g
  have hh_pos : 0 < orderOf h := orderOf_pos h
  have hlcm_pos : 0 < Nat.lcm (orderOf g) (orderOf h) := Nat.lcm_pos hg_pos hh_pos
  refine one_div_le_one_div_of_le (by exact_mod_cast hlcm_pos) ?_
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hg_pos hh_pos) (Nat.lcm_dvd_mul (orderOf g) (orderOf h))

/-- For finite groups $G, H$, $m(G \times H) = m(G) m(H)$ holds if and only if
$\gcd(|G|, |H|) = 1$. -/
theorem Monoid.invOrderSum_prod_eq_iff_coprime {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] :
    Monoid.invOrderSum (G × H) = Monoid.invOrderSum G * Monoid.invOrderSum H ↔
      (Nat.card G).Coprime (Nat.card H) := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H
  constructor
  · intro heq
    by_contra hncop
    have hgcd_ne : (Nat.card G).gcd (Nat.card H) ≠ 1 := hncop
    let p := ((Nat.card G).gcd (Nat.card H)).minFac
    have hp : p.Prime := Nat.minFac_prime hgcd_ne
    have : Fact p.Prime := ⟨hp⟩
    have hp_dvd_G : p ∣ Nat.card G :=
      dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_dvd_H : p ∣ Nat.card H :=
      dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := G) p
      (by rwa [← Nat.card_eq_fintype_card])
    obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card (G := H) p
      (by rwa [← Nat.card_eq_fintype_card])
    have hlt_gh : ((1 : ℚ) / (orderOf g : ℚ)) * ((1 : ℚ) / (orderOf h : ℚ)) <
        (1 : ℚ) / (orderOf (g, h) : ℚ) := by
      rw [Prod.orderOf_mk, hg, hh, Nat.lcm_self, one_div_mul_one_div, ← Nat.cast_mul]
      refine one_div_lt_one_div_of_lt (by exact_mod_cast hp.pos) ?_
      exact_mod_cast (by nlinarith [hp.two_le] : p < p * p)
    have hle_term : ∀ g' : G, ∀ h' : H,
        ((1 : ℚ) / (orderOf g' : ℚ)) * ((1 : ℚ) / (orderOf h' : ℚ)) ≤
          (1 : ℚ) / (orderOf (g', h') : ℚ) := fun g' h' ↦ by
      rw [Prod.orderOf_mk, one_div_mul_one_div, ← Nat.cast_mul]
      have hdvd := Nat.le_of_dvd (Nat.mul_pos (orderOf_pos g') (orderOf_pos h'))
        (Nat.lcm_dvd_mul (orderOf g') (orderOf h'))
      exact one_div_le_one_div_of_le
        (by exact_mod_cast Nat.lcm_pos (orderOf_pos g') (orderOf_pos h'))
        (by exact_mod_cast hdvd)
    have hsum_lt : Monoid.invOrderSum G * Monoid.invOrderSum H < Monoid.invOrderSum (G × H) := by
      rw [Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum,
        Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_lt_sum (fun g' _ ↦ Finset.sum_le_sum fun h' _ ↦ hle_term g' h')
        ⟨g, Finset.mem_univ g, Finset.sum_lt_sum (fun h' _ ↦ hle_term g h')
          ⟨h, Finset.mem_univ h, hlt_gh⟩⟩
    exact hsum_lt.ne heq.symm
  · intro hcop
    rw [Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum,
      Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Prod.orderOf_mk, ((hcop.coprime_dvd_left (orderOf_dvd_natCard g)).coprime_dvd_right
      (orderOf_dvd_natCard h)).lcm_eq_mul, Nat.cast_mul, one_div_mul_one_div]

/-- For finite groups $G, H$ with $\gcd(|G|, |H|) = 1$, $m(G \times H) = m(G) m(H)$. -/
theorem Monoid.invOrderSum_prod_of_coprime {G H : Type*} [Group G] [Group H]
    [Finite G] [Finite H] (hcop : (Nat.card G).Coprime (Nat.card H)) :
    Monoid.invOrderSum (G × H) = Monoid.invOrderSum G * Monoid.invOrderSum H :=
  (Monoid.invOrderSum_prod_eq_iff_coprime).mpr hcop

/-- Multiplicativity of $m(C_n)$ on coprime natural numbers (including $m = 0$ or $n = 0$). -/
theorem Nat.Coprime.cyclicInvOrderSum_mul {m n : ℕ} (hcop : m.Coprime n) :
    Nat.cyclicInvOrderSum (m * n) = Nat.cyclicInvOrderSum m * Nat.cyclicInvOrderSum n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have : NeZero m := ⟨hm⟩; have : NeZero n := ⟨hn⟩; have : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
  let eProd : Multiplicative (ZMod m × ZMod n) ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
    ⟨⟨fun x ↦ (.ofAdd x.toAdd.1, .ofAdd x.toAdd.2), fun y ↦ .ofAdd (y.1.toAdd, y.2.toAdd),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcard : ∀ k : ℕ, [NeZero k] → Nat.card (Multiplicative (ZMod k)) = k := fun k _ ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card k]
  rw [Nat.cyclicInvOrderSum_def,
    Monoid.invOrderSum_congr ((ZMod.chineseRemainder hcop).toAddEquiv.toMultiplicative.trans eProd),
    Monoid.invOrderSum_prod_of_coprime (by rwa [hcard m, hcard n])]
  rfl

private lemma cyclicInvOrderSum_finset_prod {ι : Type*} (s : Finset ι) (a : ι → ℕ)
    (hcop : Set.Pairwise (s : Set ι) fun i j ↦ (a i).Coprime (a j)) :
    Nat.cyclicInvOrderSum (∏ i ∈ s, a i) = ∏ i ∈ s, Nat.cyclicInvOrderSum (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, (Nat.Coprime.prod_right fun j hj ↦
      hcop (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
        fun hij ↦ hi (hij ▸ hj)).cyclicInvOrderSum_mul,
      ih (hcop.mono (Finset.subset_insert i s))]

/-- Prime-power factorization $m(C_n) = \prod_{p \mid n} m(C_{p^{\nu_p(n)}})$ for $n > 0$. -/
theorem Nat.cyclicInvOrderSum_eq_prod_primeFactors {n : ℕ} (hn : 0 < n) :
    Nat.cyclicInvOrderSum n =
      ∏ p ∈ n.primeFactors, Nat.cyclicInvOrderSum (p ^ n.factorization p) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  exact cyclicInvOrderSum_finset_prod n.primeFactors (fun p ↦ p ^ n.factorization p)
    fun p hp q hq hpq ↦ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

/-- Indexed coprime direct-product multiplicativity: $m(\prod_i G_i) = \prod_i m(G_i)$. -/
theorem Monoid.invOrderSum_pi_of_pairwise_coprime {ι : Type*} [Fintype ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hcop : Pairwise fun i j ↦ (Nat.card (G i)).Coprime (Nat.card (G j))) :
    Monoid.invOrderSum (∀ i, G i) = ∏ i, Monoid.invOrderSum (G i) := by
  classical
  let _ (i : ι) := Fintype.ofFinite (G i)
  rw [Monoid.invOrderSum_eq_sum]; simp_rw [Monoid.invOrderSum_eq_sum]; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hord_eq : orderOf f = ∏ i, orderOf (f i) := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine orderOf_dvd_of_pow_eq_one (funext fun i ↦ ?_)
      rw [Pi.pow_apply, Pi.one_apply]
      exact orderOf_dvd_iff_pow_eq_one.mp
        (Finset.dvd_prod_of_mem (fun j ↦ orderOf (f j)) (Finset.mem_univ i))
    · have hord_cop : Pairwise fun i j ↦ (orderOf (f i)).Coprime (orderOf (f j)) :=
        fun i j hij ↦ ((hcop hij).coprime_dvd_left (orderOf_dvd_natCard (f i))).coprime_dvd_right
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
  simp_rw [hord_eq, Nat.cast_prod, one_div, Finset.prod_inv_distrib]

/-- Internal coprime direct-product multiplicativity for $m$ along normal complements. -/
theorem Monoid.invOrderSum_eq_mul_of_normal_isComplement {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [A.Normal] [B.Normal] (hcompl : A.IsComplement' B)
    (hcop : (Nat.card A).Coprime (Nat.card B)) :
    Monoid.invOrderSum G = Monoid.invOrderSum A * Monoid.invOrderSum B := by
  rw [← Monoid.invOrderSum_congr (Subgroup.mulEquivProdOfNormalIsComplement hcompl),
    Monoid.invOrderSum_prod_of_coprime hcop]

end DirectProducts

/-! ### Normal Quotient Inequality -/

section NormalQuotient

private lemma invOrderSum_coset_quotient_ge {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Fintype N] (x : G) :
    (1 : ℚ) / (orderOf (QuotientGroup.mk' N x) : ℚ) ≤
      ∑ a : N, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) := by
  have hN_pos : 0 < Nat.card N := Nat.card_pos
  have hord_pos : 0 < orderOf (QuotientGroup.mk' N x) := orderOf_pos _
  have hterm : ∀ a : N,
      (1 : ℚ) / ((Nat.card N : ℚ) * (orderOf (QuotientGroup.mk' N x) : ℚ)) ≤
        (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) := fun a ↦ by
    have ha1 : QuotientGroup.mk' N (a : G) = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
    have ha_q : QuotientGroup.mk' N (x * (a : G)) = QuotientGroup.mk' N x := by
      rw [map_mul, ha1, mul_one]
    have hpow_mem : (x * (a : G)) ^ orderOf (QuotientGroup.mk' N x) ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' N ((x * (a : G)) ^ orderOf (QuotientGroup.mk' N x)) = 1
      rw [map_pow, ha_q, pow_orderOf_eq_one]
    have hpow_one : (x * (a : G)) ^ (Nat.card N * orderOf (QuotientGroup.mk' N x)) = 1 := by
      rw [mul_comm, pow_mul]
      exact congrArg Subtype.val
        (pow_card_eq_one' (x := (⟨(x * (a : G)) ^ orderOf (QuotientGroup.mk' N x), hpow_mem⟩ : N)))
    have hle : orderOf (x * (a : G)) ≤ Nat.card N * orderOf (QuotientGroup.mk' N x) :=
      Nat.le_of_dvd (Nat.mul_pos hN_pos hord_pos) (orderOf_dvd_of_pow_eq_one hpow_one)
    rw [← Nat.cast_mul]
    exact one_div_le_one_div_of_le (by exact_mod_cast orderOf_pos (x * (a : G)))
      (by exact_mod_cast hle)
  calc (1 : ℚ) / (orderOf (QuotientGroup.mk' N x) : ℚ)
      = (Nat.card N : ℚ) *
          ((1 : ℚ) / ((Nat.card N : ℚ) * (orderOf (QuotientGroup.mk' N x) : ℚ))) := by
        have hN_ne : (Nat.card N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        field_simp [hN_ne]
    _ = ∑ _a : N, (1 : ℚ) / ((Nat.card N : ℚ) * (orderOf (QuotientGroup.mk' N x) : ℚ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ ≤ ∑ a : N, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) :=
        Finset.sum_le_sum fun a _ ↦ hterm a

/-- For a normal subgroup $N \unlhd G$ of a finite group $G$, $m(G / N) \le m(G)$. -/
theorem Group.invOrderSum_quotient_le {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Monoid.invOrderSum (G ⧸ N) ≤ Monoid.invOrderSum G := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite N
  let _ := Fintype.ofFinite (G ⧸ N)
  let s : G ⧸ N → G := Function.surjInv (QuotientGroup.mk'_surjective N)
  have hs : ∀ q : G ⧸ N, QuotientGroup.mk' N (s q) = q :=
    fun q ↦ Function.surjInv_eq (QuotientGroup.mk'_surjective N) q
  let e : (G ⧸ N) × N ≃ G :=
    { toFun := fun ⟨q, a⟩ ↦ s q * (a : G)
      invFun := fun g ↦
        ⟨QuotientGroup.mk' N g, ⟨(s (QuotientGroup.mk' N g))⁻¹ * g, by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' N ((s (QuotientGroup.mk' N g))⁻¹ * g) = 1
          rw [map_mul, map_inv, hs, inv_mul_cancel]⟩⟩
      left_inv := fun ⟨q, a⟩ ↦ by
        have ha1 : QuotientGroup.mk' N (a : G) = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
        have hq : QuotientGroup.mk' N (s q * (a : G)) = q := by
          rw [map_mul, ha1, mul_one, hs]
        exact Prod.ext hq (Subtype.ext (by simp [hq]))
      right_inv := fun g ↦ by simp }
  rw [Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum,
    ← Fintype.sum_equiv e (fun x ↦ (1 : ℚ) / (orderOf (e x) : ℚ))
      (fun g ↦ (1 : ℚ) / (orderOf g : ℚ)) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  have hge := invOrderSum_coset_quotient_ge N (s q)
  rw [hs q] at hge
  exact hge

/-- For a normal subgroup $N \unlhd G$ of a finite group $G$, $m(G / N) = m(G)$ if and only if
$N = \bot$. -/
theorem Group.invOrderSum_quotient_eq_iff {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Monoid.invOrderSum (G ⧸ N) = Monoid.invOrderSum G ↔ N = ⊥ := by
  classical
  constructor
  · intro heq
    by_contra hne
    have hnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hne
    let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite N
    let _ := Fintype.ofFinite (G ⧸ N)
    let s : G ⧸ N → G := Function.surjInv (QuotientGroup.mk'_surjective N)
    have hs : ∀ q : G ⧸ N, QuotientGroup.mk' N (s q) = q :=
      fun q ↦ Function.surjInv_eq (QuotientGroup.mk'_surjective N) q
    let e : (G ⧸ N) × N ≃ G :=
      { toFun := fun ⟨q, a⟩ ↦ s q * (a : G)
        invFun := fun g ↦
          ⟨QuotientGroup.mk' N g, ⟨(s (QuotientGroup.mk' N g))⁻¹ * g, by
            rw [← QuotientGroup.eq_one_iff]
            change QuotientGroup.mk' N ((s (QuotientGroup.mk' N g))⁻¹ * g) = 1
            rw [map_mul, map_inv, hs, inv_mul_cancel]⟩⟩
        left_inv := fun ⟨q, a⟩ ↦ by
          have ha1 : QuotientGroup.mk' N (a : G) = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
          have hq : QuotientGroup.mk' N (s q * (a : G)) = q := by
            rw [map_mul, ha1, mul_one, hs]
          exact Prod.ext hq (Subtype.ext (by simp [hq]))
        right_inv := fun g ↦ by simp }
    have h1_lt : (1 : ℚ) / (orderOf (1 : G ⧸ N) : ℚ) <
        ∑ a : N, (1 : ℚ) / (orderOf (s 1 * (a : G)) : ℚ) := by
      have hs1 : s 1 ∈ N := (QuotientGroup.eq_one_iff (s 1)).mp (hs 1)
      let eN : N ≃ N :=
        { toFun := fun a ↦ ⟨s 1 * (a : G), N.mul_mem hs1 a.property⟩
          invFun := fun b ↦ ⟨(s 1)⁻¹ * (b : G), N.mul_mem (N.inv_mem hs1) b.property⟩
          left_inv := fun a ↦ Subtype.ext (by simp)
          right_inv := fun b ↦ Subtype.ext (by simp) }
      have hsum_N : ∑ a : N, (1 : ℚ) / (orderOf (s 1 * (a : G)) : ℚ) =
          Monoid.invOrderSum N := by
        rw [Monoid.invOrderSum_eq_sum]
        exact Fintype.sum_equiv eN _ _ fun a ↦ by simp [eN]
      rw [orderOf_one, Nat.cast_one, div_one, hsum_N]
      exact Monoid.one_lt_invOrderSum N
    have hlt : Monoid.invOrderSum (G ⧸ N) < Monoid.invOrderSum G := by
      rw [Monoid.invOrderSum_eq_sum, Monoid.invOrderSum_eq_sum,
        ← Fintype.sum_equiv e (fun x ↦ (1 : ℚ) / (orderOf (e x) : ℚ))
          (fun g ↦ (1 : ℚ) / (orderOf g : ℚ)) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨1, Finset.mem_univ 1, h1_lt⟩
      have hge := invOrderSum_coset_quotient_ge N (s q)
      rw [hs q] at hge
      exact hge
    exact hlt.ne heq
  · rintro rfl
    exact Monoid.invOrderSum_congr QuotientGroup.quotientBot

end NormalQuotient

/-! ### Normal Cyclic Sylow $p$-Subgroups -/

section NormalCyclicSylow

private lemma inv_mul_pow_mul' {G : Type*} [Group G] (y a : G) (s : ℕ) :
    y⁻¹ * a ^ s * y = (y⁻¹ * a * y) ^ s := by
  induction s with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ← ih]; group

private lemma orderOf_quotientMk_eq_of_sylow_coprime {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {P : Subgroup G} [P.Normal] (hP : IsPGroup p P) {y : G}
    (hcop : p.Coprime (orderOf y)) :
    orderOf (QuotientGroup.mk' P y) = orderOf y := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  refine Nat.dvd_antisymm (orderOf_map_dvd (QuotientGroup.mk' P) y) ?_
  have hmem : y ^ orderOf (QuotientGroup.mk' P y) ∈ P := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' P (y ^ orderOf (QuotientGroup.mk' P y)) = 1
    rw [map_pow, pow_orderOf_eq_one]
  exact orderOf_dvd_of_pow_eq_one (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (hcop.pow_left k)
    (by simpa [hk] using orderOf_dvd_natCard (⟨y ^ orderOf (QuotientGroup.mk' P y), hmem⟩ : P))
    (by rw [orderOf_pow]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))

private lemma mul_pow_eq_of_conj_eq_pow' {G : Type*} [Group G] {y a : G} {r : ℕ}
    (hconj : y⁻¹ * a * y = a ^ r) (m : ℕ) :
    (y * a) ^ m = y ^ m * a ^ (∑ i ∈ Finset.range m, r ^ i) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hcomm_pow : ∀ s : ℕ, a ^ s * y = y * a ^ (r * s) := fun s ↦ by
      calc a ^ s * y = y * (y⁻¹ * a ^ s * y) := by group
        _ = y * a ^ (r * s) := by rw [inv_mul_pow_mul', hconj, ← pow_mul]
    calc (y * a) ^ (k + 1) = y ^ k * (a ^ (∑ i ∈ Finset.range k, r ^ i) * y) * a := by
          rw [pow_succ, ih]; group
      _ = (y ^ k * y) * (a ^ (r * ∑ i ∈ Finset.range k, r ^ i) * a) := by rw [hcomm_pow]; group
      _ = y ^ (k + 1) * a ^ (∑ i ∈ Finset.range (k + 1), r ^ i) := by
          rw [← pow_succ, ← pow_succ, Finset.sum_range_succ', pow_zero, Finset.mul_sum]
          simp [pow_succ']

private lemma sub_one_mul_geom_sum' (r m : ℕ) (hr1 : 1 ≤ r) :
    (r - 1) * (∑ i ∈ Finset.range m, r ^ i) = r ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Nat.one_le_pow k r (by omega); have h2 := Nat.one_le_pow (k + 1) r (by omega)
    zify [hr1, h1, h2]; ring

private lemma modEq_one_pow_of_modEq_one_prime' {p r m k : ℕ} (hp : p.Prime)
    (hcop : p.Coprime m) (hr1 : 1 ≤ r) (hmodp : r ≡ 1 [MOD p]) (hmodpk : r ^ m ≡ 1 [MOD p ^ k]) :
    r ≡ 1 [MOD p ^ k] := by
  have hsum_mod : ∀ t : ℕ, ∑ i ∈ Finset.range t, r ^ i ≡ t [MOD p] := fun t ↦ by
    induction t with
    | zero => simp [Nat.ModEq]
    | succ j ih => rw [Finset.sum_range_succ]; simpa using ih.add (hmodp.pow j)
  have hcop_sum : p.Coprime (∑ i ∈ Finset.range m, r ^ i) :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl
      (Nat.modEq_zero_iff_dvd.mp ((hsum_mod m).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))))
  exact ((Nat.modEq_iff_dvd' hr1).mpr ((hcop_sum.pow_left k).dvd_of_dvd_mul_right (by
    rw [sub_one_mul_geom_sum' r m hr1]
    exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m r (by omega))).mp hmodpk.symm))).symm

private lemma orderOf_mul_eq_of_not_mem_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} {P : Subgroup G} [P.Normal] [IsCyclic P] (hp : p.Prime) (hP : IsPGroup p P)
    {y : G} (hcop : p.Coprime (orderOf y)) (hy : y ∉ Subgroup.centralizer (P : Set G)) (a : P) :
    orderOf (y * (a : G)) = orderOf y := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have hk_pos : 1 ≤ k := by
    by_contra hlt
    have : Subsingleton P :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [hk, (by omega : k = 0), pow_zero])
    exact hy fun b hb ↦ by
      have hb1 : b = 1 := congrArg Subtype.val (Subsingleton.elim (⟨b, hb⟩ : P) 1); simp [hb1]
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic P›
  have hg_ord : orderOf (g : G) = p ^ k := by rw [Subgroup.orderOf_coe, hg, hk]
  have hg_gen : ∀ b : P, ∃ s : ℕ, (g : G) ^ s = (b : G) := fun b ↦ by
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq (Subgroup.zpowers g) (by rw [Nat.card_zpowers, hg])
    obtain ⟨z, hz⟩ : b ∈ Subgroup.zpowers g := htop ▸ Subgroup.mem_top b
    dsimp only at hz
    have hpos : (0 : ℤ) < (orderOf g : ℤ) := Nat.cast_pos.mpr (orderOf_pos g)
    refine ⟨(z % (orderOf g : ℤ)).toNat, ?_⟩
    have hz' : g ^ (z % (orderOf g : ℤ)).toNat = b := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg z hpos.ne'), zpow_mod_orderOf, hz]
    exact_mod_cast congrArg Subtype.val hz'
  obtain ⟨r, hr⟩ :=
      hg_gen ⟨y⁻¹ * (g : G) * y, by simpa using ‹P.Normal›.conj_mem' (g : G) g.property y⟩
  dsimp only at hr
  have hconj_all : ∀ b : P, y⁻¹ * (b : G) * y = (b : G) ^ r := fun b ↦ by
    obtain ⟨s, hs⟩ := hg_gen b
    rw [← hs, inv_mul_pow_mul', ← hr, ← pow_mul, mul_comm, pow_mul]
  have hconj_iter : ∀ j : ℕ, (y ^ j)⁻¹ * (g : G) * y ^ j = (g : G) ^ (r ^ j) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc (y ^ (j + 1))⁻¹ * (g : G) * y ^ (j + 1)
          = y⁻¹ * ((y ^ j)⁻¹ * (g : G) * y ^ j) * y := by rw [pow_succ, mul_inv_rev]; group
        _ = (y⁻¹ * (g : G) * y) ^ (r ^ j) := by rw [ih, inv_mul_pow_mul']
        _ = (g : G) ^ (r ^ (j + 1)) := by rw [← hr, ← pow_mul, pow_succ']
  set m := orderOf y
  have hrm_mod : r ^ m ≡ 1 [MOD p ^ k] := by
    have h1 : (g : G) ^ (r ^ m) = (g : G) ^ 1 := by
      rw [← hconj_iter m, pow_orderOf_eq_one]; simp
    rwa [pow_eq_pow_iff_modEq, hg_ord] at h1
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hpk2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    rw [(by omega : r = 0), zero_pow (orderOf_pos y).ne', Nat.ModEq, Nat.zero_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p ^ k)] at hrm_mod; omega
  have hr_nmodpk : ¬ r ≡ 1 [MOD p ^ k] := fun hmodpk ↦ hy fun b hb ↦ by
    have hb_ord : orderOf b ∣ p ^ k := by
      have h1 := orderOf_dvd_natCard (⟨b, hb⟩ : P); rwa [← Subgroup.orderOf_coe, hk] at h1
    have hbr : b ^ r = b := by simpa using pow_eq_pow_iff_modEq.mpr (hmodpk.of_dvd hb_ord)
    have h1 : y⁻¹ * b * y = b := by simpa [hbr] using hconj_all ⟨b, hb⟩
    calc b * y = y * (y⁻¹ * b * y) := by group
      _ = y * b := by rw [h1]
  have hcop_r1 : p.Coprime (r - 1) := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
    hr_nmodpk (modEq_one_pow_of_modEq_one_prime' hp hcop hr1
      ((Nat.modEq_iff_dvd' hr1).mpr hdvd).symm hrm_mod)
  have hpk_dvd_sum : p ^ k ∣ ∑ i ∈ Finset.range m, r ^ i :=
    (hcop_r1.pow_left k).dvd_of_dvd_mul_left (by
      rw [sub_one_mul_geom_sum' r m hr1]
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow m r (by omega))).mp hrm_mod.symm)
  refine Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one (by
      rw [mul_pow_eq_of_conj_eq_pow' (hconj_all a) m, pow_orderOf_eq_one, one_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp (dvd_trans
        (by have h1 := orderOf_dvd_natCard a; rwa [← Subgroup.orderOf_coe, hk] at h1)
        hpk_dvd_sum)))
    (by
      have ha1 : QuotientGroup.mk' P (a : G) = 1 := (QuotientGroup.eq_one_iff _).mpr a.property
      have hq : QuotientGroup.mk' P (y * (a : G)) = QuotientGroup.mk' P y := by
        rw [map_mul, ha1, mul_one]
      have hdvd := orderOf_map_dvd (QuotientGroup.mk' P) (y * (a : G))
      rwa [hq, orderOf_quotientMk_eq_of_sylow_coprime hP hcop] at hdvd)

private lemma exists_coset_rep_of_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [(P : Subgroup G).Normal] (x : G) :
    ∃ y : G, x⁻¹ * y ∈ (P : Subgroup G) ∧
      orderOf y = orderOf (QuotientGroup.mk' (P : Subgroup G) x) ∧
      p.Coprime (orderOf y) := by
  let m := orderOf (QuotientGroup.mk' (P : Subgroup G) x)
  have hm_pos : 0 < m := orderOf_pos _
  have hm_dvd : m ∣ (P : Subgroup G).index := by
    rw [Subgroup.index_eq_card]
    exact orderOf_dvd_natCard _
  have hcop_pm : p.Coprime m :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun hdvd ↦ P.not_dvd_index (hdvd.trans hm_dvd)
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hcop_card : (Nat.card (P : Subgroup G)).Coprime m := by
    rw [hk]; exact hcop_pm.pow_left k
  let c : ℕ := (Nat.gcdA (Nat.card (P : Subgroup G)) m).natMod m
  have hbez : Nat.card (P : Subgroup G) * c ≡ 1 [MOD m] := by
    have h1 := Nat.gcd_eq_gcd_ab (Nat.card (P : Subgroup G)) m
    rw [hcop_card.gcd_eq_one] at h1
    push_cast at h1
    have hmod : ((Nat.card (P : Subgroup G) : ℤ) * Nat.gcdA (Nat.card (P : Subgroup G)) m : ℤ) ≡
        1 [ZMOD (m : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB (Nat.card (P : Subgroup G)) m, ?_⟩
      linarith
    have hnatMod : (c : ℤ) ≡ Nat.gcdA (Nat.card (P : Subgroup G)) m [ZMOD (m : ℤ)] := by
      dsimp only [c]
      rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm_pos.ne')),
        Int.modEq_iff_dvd]
      refine ⟨Nat.gcdA (Nat.card (P : Subgroup G)) m / m, ?_⟩
      have hdiv := Int.mul_ediv_add_emod (Nat.gcdA (Nat.card (P : Subgroup G)) m) (m : ℤ)
      linarith
    have h2 : ((Nat.card (P : Subgroup G) : ℤ) * (c : ℤ) : ℤ) ≡ 1 [ZMOD (m : ℤ)] :=
      (Int.ModEq.mul_left _ hnatMod).trans hmod
    exact Int.natCast_modEq_iff.mp (by exact_mod_cast h2)
  let e : ℕ := Nat.card (P : Subgroup G) * c
  let y : G := x ^ e
  have hq_y : QuotientGroup.mk' (P : Subgroup G) y = QuotientGroup.mk' (P : Subgroup G) x := by
    change QuotientGroup.mk' (P : Subgroup G) (x ^ e) = QuotientGroup.mk' (P : Subgroup G) x
    rw [map_pow]
    calc (QuotientGroup.mk' (P : Subgroup G) x) ^ e
        = (QuotientGroup.mk' (P : Subgroup G) x) ^ (e % m) := by
          conv_lhs => rw [← Nat.div_add_mod e m, pow_add, pow_mul, pow_orderOf_eq_one,
            one_pow, one_mul]
      _ = (QuotientGroup.mk' (P : Subgroup G) x) ^ (1 % m) := by rw [hbez]
      _ = QuotientGroup.mk' (P : Subgroup G) x := by
          rcases eq_or_ne m 1 with hm1 | hm1
          · rw [hm1, Nat.mod_one, pow_zero]
            exact (orderOf_eq_one_iff.mp hm1).symm
          · rw [Nat.mod_eq_of_lt (lt_of_le_of_ne hm_pos hm1.symm), pow_one]
  have hdvd1 : m ∣ orderOf y := by
    have h1 := orderOf_map_dvd (QuotientGroup.mk' (P : Subgroup G)) y
    rwa [hq_y] at h1
  have hdvd2 : orderOf y ∣ m := by
    refine orderOf_dvd_of_pow_eq_one ?_
    have hxm_mem : x ^ m ∈ (P : Subgroup G) := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' (P : Subgroup G) (x ^ m) = 1
      rw [map_pow, pow_orderOf_eq_one]
    have hpow_card : (x ^ m) ^ Nat.card (P : Subgroup G) = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨x ^ m, hxm_mem⟩ : P)))
    calc y ^ m = (x ^ m) ^ e := by simp only [y, ← pow_mul, mul_comm]
      _ = ((x ^ m) ^ Nat.card (P : Subgroup G)) ^ c := by simp only [e, pow_mul]
      _ = 1 := by rw [hpow_card, one_pow]
  have hord_y : orderOf y = m := Nat.dvd_antisymm hdvd2 hdvd1
  refine ⟨y, ?_, hord_y, hord_y ▸ hcop_pm⟩
  rw [← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' (P : Subgroup G) (x⁻¹ * y) = 1
  rw [map_mul, map_inv, hq_y, inv_mul_cancel]

private lemma sylow_coset_sum_shift {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] (x : G)
    [Fintype P] :
    ∃ y : G, (∑ a : P, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) =
        ∑ a : P, (1 : ℚ) / (orderOf (y * (a : G)) : ℚ)) ∧
      orderOf y = orderOf (QuotientGroup.mk' (P : Subgroup G) x) ∧
      p.Coprime (orderOf y) ∧
      (y ∈ Subgroup.centralizer ((P : Subgroup G) : Set G) ↔
        x ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)) := by
  obtain ⟨y, hxy, hy_ord, hcop_y⟩ := exists_coset_rep_of_sylow P x
  let d : P := ⟨x⁻¹ * y, hxy⟩
  let e : P ≃ P :=
    { toFun := fun a ↦ d * a
      invFun := fun b ↦ d⁻¹ * b
      left_inv := fun a ↦ by simp
      right_inv := fun b ↦ by simp }
  refine ⟨y, ?_, hy_ord, hcop_y, ?_⟩
  · refine (Fintype.sum_equiv e _ (fun a ↦ (1 : ℚ) / (orderOf (x * (a : G)) : ℚ))
      (fun a ↦ ?_)).symm
    change (1 : ℚ) / (orderOf (y * (a : G)) : ℚ) =
      (1 : ℚ) / (orderOf (x * ((x⁻¹ * y) * (a : G))) : ℚ)
    have heq : x * ((x⁻¹ * y) * (a : G)) = y * (a : G) := by group
    rw [heq]
  · let _ : CommGroup P := ‹IsCyclic P›.commGroup
    have hd_cent : (d : G) ∈ Subgroup.centralizer ((P : Subgroup G) : Set G) := fun b hb ↦
      congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) d)
    have hxd : x * (d : G) = y := by simp only [d]; group
    rw [← hxd]
    constructor
    · intro hxy_c b hb
      have h1 := hxy_c b hb
      have h2 := hd_cent b hb
      calc b * x = b * (x * (d : G)) * (d : G)⁻¹ := by group
        _ = (x * (d : G)) * b * (d : G)⁻¹ := by rw [h1]
        _ = x * ((d : G) * b) * (d : G)⁻¹ := by group
        _ = x * (b * (d : G)) * (d : G)⁻¹ := by rw [h2]
        _ = x * b := by group
    · intro hx_c
      exact Subgroup.mul_mem _ hx_c hd_cent

private lemma sylow_coset_sum_of_mem_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] (x : G)
    [Fintype P] (hx : x ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)) :
    ∑ a : P, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) =
      Monoid.invOrderSum P / (orderOf (QuotientGroup.mk' (P : Subgroup G) x) : ℚ) := by
  obtain ⟨y, hshift, hy_ord, hcop_y, hy_iff⟩ := sylow_coset_sum_shift P x
  have hy_c : y ∈ Subgroup.centralizer ((P : Subgroup G) : Set G) := hy_iff.mpr hx
  rw [hshift, Monoid.invOrderSum_eq_sum]
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcomm : Commute y (a : G) := (hy_c (a : G) a.property).symm
  obtain ⟨k, hk⟩ := P.isPGroup a
  have ha_dvd : orderOf (a : G) ∣ p ^ k := by
    rw [Subgroup.orderOf_coe]; exact orderOf_dvd_of_pow_eq_one hk
  rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime
      ((hcop_y.symm.pow_right k).coprime_dvd_right ha_dvd),
    Subgroup.orderOf_coe, hy_ord, Nat.cast_mul, mul_inv]
  ring

private lemma sylow_coset_sum_of_not_mem_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] (x : G)
    [Fintype P] (hx : x ∉ Subgroup.centralizer ((P : Subgroup G) : Set G)) :
    ∑ a : P, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) =
      (Nat.card P : ℚ) / (orderOf (QuotientGroup.mk' (P : Subgroup G) x) : ℚ) := by
  obtain ⟨y, hshift, hy_ord, hcop_y, hy_iff⟩ := sylow_coset_sum_shift P x
  have hy_c : y ∉ Subgroup.centralizer ((P : Subgroup G) : Set G) := mt hy_iff.mp hx
  have hord_eq : ∀ a : P, orderOf (y * (a : G)) = orderOf y :=
    orderOf_mul_eq_of_not_mem_centralizer Fact.out P.isPGroup hcop_y hy_c
  rw [hshift]
  simp_rw [hord_eq, hy_ord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, mul_one_div]

/-- Coset inequality for a cyclic normal Sylow $p$-subgroup $P \unlhd G$:
$m(P) / \mathrm{ord}(P x) \le \sum_{a \in P} 1 / \mathrm{ord}(x a)$. -/
theorem Sylow.invOrderSum_coset_le {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal]
    [Fintype P] (x : G) :
    Monoid.invOrderSum P / (orderOf (QuotientGroup.mk' (P : Subgroup G) x) : ℚ) ≤
      ∑ a : P, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) := by
  by_cases hx : x ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)
  · rw [sylow_coset_sum_of_mem_centralizer P x hx]
  · rw [sylow_coset_sum_of_not_mem_centralizer P x hx]
    have hP_nt : Nontrivial P := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hx fun b hb ↦ by
        have hb1 : b = 1 := congrArg Subtype.val (Subsingleton.elim (⟨b, hb⟩ : P) 1)
        simp [hb1]
    have hord_pos : (0 : ℚ) < orderOf (QuotientGroup.mk' (P : Subgroup G) x) :=
      Nat.cast_pos.mpr (orderOf_pos _)
    exact div_le_div_of_nonneg_right (Monoid.invOrderSum_lt_card P).le hord_pos.le

/-- Equality holds in `Sylow.invOrderSum_coset_le` if and only if $x$ centralizes $P$. -/
theorem Sylow.invOrderSum_coset_eq_iff_mem_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal]
    [Fintype P] (x : G) :
    ∑ a : P, (1 : ℚ) / (orderOf (x * (a : G)) : ℚ) =
        Monoid.invOrderSum P / (orderOf (QuotientGroup.mk' (P : Subgroup G) x) : ℚ) ↔
      x ∈ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
  by_cases hx : x ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)
  · exact iff_of_true (sylow_coset_sum_of_mem_centralizer P x hx) hx
  · refine iff_of_false (ne_of_gt ?_) hx
    rw [sylow_coset_sum_of_not_mem_centralizer P x hx]
    have hP_nt : Nontrivial P := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hx fun b hb ↦ by
        have hb1 : b = 1 := congrArg Subtype.val (Subsingleton.elim (⟨b, hb⟩ : P) 1)
        simp [hb1]
    have hord_pos : (0 : ℚ) < orderOf (QuotientGroup.mk' (P : Subgroup G) x) :=
      Nat.cast_pos.mpr (orderOf_pos _)
    exact div_lt_div_of_pos_right (Monoid.invOrderSum_lt_card P) hord_pos

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$m(P) m(G / P) \le m(G)$. -/
theorem Sylow.invOrderSum_mul_quotient_le {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    Monoid.invOrderSum P * Monoid.invOrderSum (G ⧸ (P : Subgroup G)) ≤
      Monoid.invOrderSum G := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite (G ⧸ (P : Subgroup G))
  let s : G ⧸ (P : Subgroup G) → G := Function.surjInv (QuotientGroup.mk'_surjective _)
  have hs : ∀ q, QuotientGroup.mk' (P : Subgroup G) (s q) = q :=
    fun q ↦ Function.surjInv_eq (QuotientGroup.mk'_surjective _) q
  let e : (G ⧸ (P : Subgroup G)) × P ≃ G :=
    { toFun := fun ⟨q, a⟩ ↦ s q * (a : G)
      invFun := fun g ↦
        ⟨QuotientGroup.mk' _ g, ⟨(s (QuotientGroup.mk' _ g))⁻¹ * g, by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' (P : Subgroup G) ((s (QuotientGroup.mk' _ g))⁻¹ * g) = 1
          rw [map_mul, map_inv, hs, inv_mul_cancel]⟩⟩
      left_inv := fun ⟨q, a⟩ ↦ by
        have ha1 : QuotientGroup.mk' (P : Subgroup G) (a : G) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr a.property
        have hq : QuotientGroup.mk' (P : Subgroup G) (s q * (a : G)) = q := by
          rw [map_mul, ha1, mul_one, hs]
        exact Prod.ext hq (Subtype.ext (by simp [hq]))
      right_inv := fun g ↦ by simp }
  rw [Monoid.invOrderSum_eq_sum (G ⧸ (P : Subgroup G)), Monoid.invOrderSum_eq_sum G,
    ← Fintype.sum_equiv e (fun x ↦ (1 : ℚ) / (orderOf (e x) : ℚ))
      (fun g ↦ (1 : ℚ) / (orderOf g : ℚ)) (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [mul_one_div]
  have hle := Sylow.invOrderSum_coset_le P (s q)
  rw [hs q] at hle
  exact hle

/-- For a cyclic normal Sylow $p$-subgroup $P \unlhd G$ of a finite group $G$,
$m(P) m(G / P) = m(G)$ holds if and only if $P \le Z(G)$. -/
theorem Sylow.invOrderSum_mul_quotient_eq_iff_le_center {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [IsCyclic P] [(P : Subgroup G).Normal] :
    Monoid.invOrderSum P * Monoid.invOrderSum (G ⧸ (P : Subgroup G)) = Monoid.invOrderSum G ↔
      (P : Subgroup G) ≤ Subgroup.center G := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite P
  let _ := Fintype.ofFinite (G ⧸ (P : Subgroup G))
  let s : G ⧸ (P : Subgroup G) → G := Function.surjInv (QuotientGroup.mk'_surjective _)
  have hs : ∀ q, QuotientGroup.mk' (P : Subgroup G) (s q) = q :=
    fun q ↦ Function.surjInv_eq (QuotientGroup.mk'_surjective _) q
  let e : (G ⧸ (P : Subgroup G)) × P ≃ G :=
    { toFun := fun ⟨q, a⟩ ↦ s q * (a : G)
      invFun := fun g ↦
        ⟨QuotientGroup.mk' _ g, ⟨(s (QuotientGroup.mk' _ g))⁻¹ * g, by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk' (P : Subgroup G) ((s (QuotientGroup.mk' _ g))⁻¹ * g) = 1
          rw [map_mul, map_inv, hs, inv_mul_cancel]⟩⟩
      left_inv := fun ⟨q, a⟩ ↦ by
        have ha1 : QuotientGroup.mk' (P : Subgroup G) (a : G) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr a.property
        have hq : QuotientGroup.mk' (P : Subgroup G) (s q * (a : G)) = q := by
          rw [map_mul, ha1, mul_one, hs]
        exact Prod.ext hq (Subtype.ext (by simp [hq]))
      right_inv := fun g ↦ by simp }
  constructor
  · intro heq
    by_contra hncent
    have hnot : ∃ x : G, x ∉ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
      by_contra hall
      push Not at hall
      apply hncent
      intro a ha
      rw [Subgroup.mem_center_iff]
      exact fun g ↦ (hall g a ha).symm
    obtain ⟨x, hx⟩ := hnot
    let q₀ := QuotientGroup.mk' (P : Subgroup G) x
    have hsq₀ : s q₀ ∉ Subgroup.centralizer ((P : Subgroup G) : Set G) := by
      intro hmem
      apply hx
      let _ : CommGroup P := ‹IsCyclic P›.commGroup
      have hdiff : (s q₀)⁻¹ * x ∈ (P : Subgroup G) := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' (P : Subgroup G) ((s q₀)⁻¹ * x) = 1
        rw [map_mul, map_inv, hs]; exact inv_mul_cancel _
      have hdiff_c : (s q₀)⁻¹ * x ∈ Subgroup.centralizer ((P : Subgroup G) : Set G) := fun b hb ↦
        congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨(s q₀)⁻¹ * x, hdiff⟩)
      have heqx : s q₀ * ((s q₀)⁻¹ * x) = x := by group
      rw [← heqx]
      exact Subgroup.mul_mem _ hmem hdiff_c
    have hq₀_lt : Monoid.invOrderSum P * ((1 : ℚ) / (orderOf q₀ : ℚ)) <
        ∑ a : P, (1 : ℚ) / (orderOf (e (q₀, a)) : ℚ) := by
      change Monoid.invOrderSum P * ((1 : ℚ) / (orderOf q₀ : ℚ)) <
        ∑ a : P, (1 : ℚ) / (orderOf (s q₀ * (a : G)) : ℚ)
      rw [mul_one_div]
      have hle := Sylow.invOrderSum_coset_le P (s q₀)
      have hne : ∑ a : P, (1 : ℚ) / (orderOf (s q₀ * (a : G)) : ℚ) ≠
          Monoid.invOrderSum P / (orderOf (QuotientGroup.mk' (P : Subgroup G) (s q₀)) : ℚ) :=
        fun h ↦ hsq₀ ((Sylow.invOrderSum_coset_eq_iff_mem_centralizer P (s q₀)).mp h)
      have hlt' := lt_of_le_of_ne hle hne.symm
      rwa [hs q₀] at hlt'
    have hlt : Monoid.invOrderSum P * Monoid.invOrderSum (G ⧸ (P : Subgroup G)) <
        Monoid.invOrderSum G := by
      rw [Monoid.invOrderSum_eq_sum (G ⧸ (P : Subgroup G)), Monoid.invOrderSum_eq_sum G,
        ← Fintype.sum_equiv e (fun x ↦ (1 : ℚ) / (orderOf (e x) : ℚ))
          (fun g ↦ (1 : ℚ) / (orderOf g : ℚ)) (fun _ ↦ rfl),
        Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨q₀, Finset.mem_univ q₀, hq₀_lt⟩
      change Monoid.invOrderSum P * ((1 : ℚ) / (orderOf q : ℚ)) ≤
        ∑ a : P, (1 : ℚ) / (orderOf (s q * (a : G)) : ℚ)
      rw [mul_one_div]
      have hle := Sylow.invOrderSum_coset_le P (s q)
      rw [hs q] at hle
      exact hle
    exact hlt.ne heq
  · intro hcent
    rw [Monoid.invOrderSum_eq_sum (G ⧸ (P : Subgroup G)), Monoid.invOrderSum_eq_sum G,
      ← Fintype.sum_equiv e (fun x ↦ (1 : ℚ) / (orderOf (e x) : ℚ))
        (fun g ↦ (1 : ℚ) / (orderOf g : ℚ)) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change Monoid.invOrderSum P * ((1 : ℚ) / (orderOf q : ℚ)) =
      ∑ a : P, (1 : ℚ) / (orderOf (s q * (a : G)) : ℚ)
    have hsq_c : s q ∈ Subgroup.centralizer ((P : Subgroup G) : Set G) := fun a ha ↦
      (Subgroup.mem_center_iff.mp (hcent ha) (s q)).symm
    have heq' := ((Sylow.invOrderSum_coset_eq_iff_mem_centralizer P (s q)).mpr hsq_c).symm
    rw [hs q] at heq'
    rw [mul_one_div]
    exact heq'

end NormalCyclicSylow

/-! ### Cyclic Minimization Theorem (Azad--Khosravi--Rashidi) -/

section CyclicMinimization

private lemma sum_divisors_totient_div_eq_inv {n k : ℕ} (hn : 0 < n) (hk : k ∣ n) :
    ∑ d ∈ n.divisors.filter (k ∣ ·), ((n / d).totient : ℚ) / (n : ℚ) = (1 : ℚ) / (k : ℚ) := by
  have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk hn
  have hnk_pos : 0 < n / k := Nat.div_pos (Nat.le_of_dvd hn hk) hk_pos
  have hbij : ∑ d ∈ n.divisors.filter (k ∣ ·), ((n / d).totient : ℚ) =
      ∑ m ∈ (n / k).divisors, (m.totient : ℚ) := by
    refine Finset.sum_bij (fun d _ ↦ n / d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro d hd
      obtain ⟨hd_mem, hkd⟩ := Finset.mem_filter.mp hd
      have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
      rw [Nat.mem_divisors]
      refine ⟨?_, hnk_pos.ne'⟩
      obtain ⟨t, ht⟩ := hkd
      refine ⟨t, Nat.mul_left_cancel hk_pos ?_⟩
      calc k * (n / k) = n := Nat.mul_div_cancel' hk
        _ = d * (n / d) := (Nat.mul_div_cancel' hd_dvd).symm
        _ = (k * t) * (n / d) := by rw [ht]
        _ = k * (n / d * t) := by ring
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₁).1
      have h2 := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd₂).1
      have hmul : n / d₁ * d₁ = n / d₂ * d₂ :=
        (Nat.div_mul_cancel h1).trans (Nat.div_mul_cancel h2).symm
      rw [heq] at hmul
      exact Nat.mul_left_cancel (Nat.div_pos (Nat.le_of_dvd hn h2)
        (Nat.pos_of_dvd_of_pos h2 hn)) hmul
    · intro m hm
      have hm_dvd : m ∣ n / k := Nat.dvd_of_mem_divisors hm
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hnk_pos
      have hm_dvd_n : m ∣ n := dvd_trans hm_dvd (Nat.div_dvd_of_dvd hk)
      refine ⟨n / m, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd hm_dvd_n, hn.ne'⟩, ?_⟩, Nat.div_div_self hm_dvd_n hn.ne'⟩
      obtain ⟨t, ht⟩ := hm_dvd
      refine ⟨t, Nat.mul_left_cancel hm_pos ?_⟩
      calc m * (n / m) = n := Nat.mul_div_cancel' hm_dvd_n
        _ = k * (n / k) := (Nat.mul_div_cancel' hk).symm
        _ = k * (m * t) := by rw [ht]
        _ = m * (k * t) := by ring
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hbij, ← Nat.cast_sum, Nat.sum_totient]
  have hn_eq : (n : ℚ) = (k : ℚ) * ((n / k : ℕ) : ℚ) := by
    exact_mod_cast (Nat.mul_div_cancel' hk).symm
  have hnk_ne : ((n / k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hnk_pos.ne'
  rw [hn_eq, mul_inv, mul_left_comm, mul_inv_cancel₀ hnk_ne, mul_one, one_mul]

/-- **Frobenius--Euler identity for $m(G)$**: in any finite group $G$,
$m(G) = \sum_{d \mid |G|} \frac{\varphi(|G| / d)}{|G|} |S_d(G)|$. -/
theorem Group.invOrderSum_eq_sum_divisors_natCard_powSolSet {G : Type*} [Group G] [Finite G] :
    Monoid.invOrderSum G =
      ∑ d ∈ (Nat.card G).divisors,
        (((Nat.card G / d).totient : ℚ) / (Nat.card G : ℚ)) *
          (Nat.card (Monoid.powSolSet d G) : ℚ) := by
  classical
  let _ := Fintype.ofFinite G
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have hpart : ∀ x : G, (1 : ℚ) / (orderOf x : ℚ) =
      ∑ d ∈ (Nat.card G).divisors,
        if x ^ d = 1 then ((Nat.card G / d).totient : ℚ) / (Nat.card G : ℚ) else 0 := by
    intro x
    rw [← Finset.sum_filter]
    have hfilt : (Nat.card G).divisors.filter (fun d ↦ x ^ d = 1) =
        (Nat.card G).divisors.filter (orderOf x ∣ ·) := by
      ext d; simp [orderOf_dvd_iff_pow_eq_one]
    rw [hfilt]
    exact (sum_divisors_totient_div_eq_inv hG_pos (orderOf_dvd_natCard x)).symm
  rw [Monoid.invOrderSum_eq_sum]
  simp_rw [hpart]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hcard : (Finset.univ.filter (fun x : G ↦ x ^ d = 1)).card =
      Nat.card (Monoid.powSolSet d G) := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card (Monoid.powSolSet d G)]
    congr 1; ext x; simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hcard]

/-- **Azad--Khosravi--Rashidi cyclic minimization theorem**: every finite group $G$ satisfies
$m(C_{|G|}) \le m(G)$. -/
theorem Group.cyclicInvOrderSum_le_invOrderSum {G : Type*} [Group G] [Finite G] :
    Nat.cyclicInvOrderSum (Nat.card G) ≤ Monoid.invOrderSum G := by
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨hG_pos.ne'⟩
  have hcard_C : Nat.card (Multiplicative (ZMod (Nat.card G))) = Nat.card G := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hC : Nat.cyclicInvOrderSum (Nat.card G) =
      ∑ d ∈ (Nat.card G).divisors,
        (((Nat.card G / d).totient : ℚ) / (Nat.card G : ℚ)) * (d : ℚ) := by
    rw [Nat.cyclicInvOrderSum_def, Group.invOrderSum_eq_sum_divisors_natCard_powSolSet, hcard_C]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpow := (Group.isCyclic_iff_forall_dvd_natCard_powSolSet
      (G := Multiplicative (ZMod (Nat.card G)))).mp inferInstance d
      (hcard_C.symm ▸ Nat.dvd_of_mem_divisors hd)
    rw [hpow]
  rw [hC, Group.invOrderSum_eq_sum_divisors_natCard_powSolSet]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast Group.le_natCard_powSolSet (G := G) (Nat.dvd_of_mem_divisors hd)

/-- For every finite group $G$, $m(C_{|G|}) = m(G)$ holds if and only if $G$ is cyclic. -/
theorem Group.cyclicInvOrderSum_eq_invOrderSum_iff {G : Type*} [Group G] [Finite G] :
    Nat.cyclicInvOrderSum (Nat.card G) = Monoid.invOrderSum G ↔ IsCyclic G := by
  constructor
  · intro heq
    rw [Group.isCyclic_iff_forall_dvd_natCard_powSolSet]
    intro d hd
    have hG_pos : 0 < Nat.card G := Nat.card_pos
    have : NeZero (Nat.card G) := ⟨hG_pos.ne'⟩
    have hcard_C : Nat.card (Multiplicative (ZMod (Nat.card G))) = Nat.card G := by
      rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
    have hC : Nat.cyclicInvOrderSum (Nat.card G) =
        ∑ d' ∈ (Nat.card G).divisors,
          (((Nat.card G / d').totient : ℚ) / (Nat.card G : ℚ)) * (d' : ℚ) := by
      rw [Nat.cyclicInvOrderSum_def, Group.invOrderSum_eq_sum_divisors_natCard_powSolSet, hcard_C]
      refine Finset.sum_congr rfl fun d' hd' ↦ ?_
      have hpow := (Group.isCyclic_iff_forall_dvd_natCard_powSolSet
        (G := Multiplicative (ZMod (Nat.card G)))).mp inferInstance d'
        (hcard_C.symm ▸ Nat.dvd_of_mem_divisors hd')
      rw [hpow]
    rw [hC, Group.invOrderSum_eq_sum_divisors_natCard_powSolSet] at heq
    have hcoeff_pos : ∀ d' ∈ (Nat.card G).divisors,
        (0 : ℚ) < ((Nat.card G / d').totient : ℚ) / (Nat.card G : ℚ) := fun d' hd' ↦ by
      have hd'_dvd := Nat.dvd_of_mem_divisors hd'
      have htot_pos : 0 < (Nat.card G / d').totient := Nat.totient_pos.mpr
        (Nat.div_pos (Nat.le_of_dvd hG_pos hd'_dvd) (Nat.pos_of_dvd_of_pos hd'_dvd hG_pos))
      positivity
    have hterm_le : ∀ d' ∈ (Nat.card G).divisors,
        (((Nat.card G / d').totient : ℚ) / (Nat.card G : ℚ)) * (d' : ℚ) ≤
          (((Nat.card G / d').totient : ℚ) / (Nat.card G : ℚ)) *
            (Nat.card (Monoid.powSolSet d' G) : ℚ) := fun d' hd' ↦
      mul_le_mul_of_nonneg_left
        (by exact_mod_cast Group.le_natCard_powSolSet (G := G) (Nat.dvd_of_mem_divisors hd'))
        (hcoeff_pos d' hd').le
    have hd_mem : d ∈ (Nat.card G).divisors := Nat.mem_divisors.mpr ⟨hd, hG_pos.ne'⟩
    by_contra hne
    have hlt_d : (((Nat.card G / d).totient : ℚ) / (Nat.card G : ℚ)) * (d : ℚ) <
        (((Nat.card G / d).totient : ℚ) / (Nat.card G : ℚ)) *
          (Nat.card (Monoid.powSolSet d G) : ℚ) :=
      mul_lt_mul_of_pos_left
        (by exact_mod_cast lt_of_le_of_ne (Group.le_natCard_powSolSet hd) (Ne.symm hne))
        (hcoeff_pos d hd_mem)
    exact (Finset.sum_lt_sum hterm_le ⟨d, hd_mem, hlt_d⟩).ne heq
  · intro _
    exact (IsCyclic.invOrderSum_eq G).symm

end CyclicMinimization

/-! ### Non-Vacuity `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Concrete evaluation $m(C_2) = 3 / 2$. -/
@[simp, grind =]
theorem Nat.cyclicInvOrderSum_two : Nat.cyclicInvOrderSum 2 = 3 / 2 := by
  simpa using (by rw [Nat.prime_two.cyclicInvOrderSum_pow 1]; norm_num :
    Nat.cyclicInvOrderSum (2 ^ 1) = 3 / 2)

/-- Concrete evaluation $m(C_3) = 5 / 3$. -/
@[simp, grind =]
theorem Nat.cyclicInvOrderSum_three : Nat.cyclicInvOrderSum 3 = 5 / 3 := by
  simpa using (by rw [Nat.prime_three.cyclicInvOrderSum_pow 1]; norm_num :
    Nat.cyclicInvOrderSum (3 ^ 1) = 5 / 3)

/-- Concrete evaluation $m(C_6) = 5 / 2$. -/
@[simp, grind =]
theorem Nat.cyclicInvOrderSum_six : Nat.cyclicInvOrderSum 6 = 5 / 2 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, (by decide : (2 : ℕ).Coprime 3).cyclicInvOrderSum_mul,
    Nat.cyclicInvOrderSum_two, Nat.cyclicInvOrderSum_three]
  norm_num

/-- Concrete `[Nontrivial]` non-abelian witness: $m(S_3) = 19 / 6$. -/
theorem Group.invOrderSum_perm_fin_three :
    Monoid.invOrderSum (Equiv.Perm (Fin 3)) = 19 / 6 := by
  classical
  let S : Finset (Multiset ℕ) := {0, {2}, {3}}
  have hmem : ∀ σ : Equiv.Perm (Fin 3), σ.cycleType ∈ S := fun σ ↦ by
    have hsum : σ.cycleType.sum ≤ 3 := by simpa using σ.sum_cycleType_le
    induction hct : σ.cycleType using Quotient.inductionOn with
    | h l =>
      have hge : ∀ a ∈ l, 2 ≤ a := fun a ha ↦
        Equiv.Perm.two_le_of_mem_cycleType (by rw [hct]; exact Multiset.mem_coe.mpr ha)
      have hlsum : l.sum ≤ 3 := by simpa [hct] using hsum
      match l with
      | [] => simp [S]
      | [a] =>
        have ha2 : 2 ≤ a := hge a (by simp)
        have ha3 : a ≤ 3 := by simpa using hlsum
        rcases (by omega : a = 2 ∨ a = 3) with rfl | rfl <;> simp [S]
      | a :: b :: t =>
        have ha2 : 2 ≤ a := hge a (by simp)
        have hb2 : 2 ≤ b := hge b (by simp)
        have h1 : a + (b + t.sum) ≤ 3 := by simpa using hlsum
        omega
  rw [Monoid.invOrderSum_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to (g := Equiv.Perm.cycleType) (t := S) fun σ _ ↦ hmem σ]
  have hfib : ∀ m ∈ S,
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.cycleType = m),
        (1 : ℚ) / (orderOf σ : ℚ) =
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.cycleType = m)).card : ℚ) /
          (m.lcm : ℚ) := fun m _ ↦ by
    rw [Finset.sum_congr rfl fun σ hσ ↦ by
        rw [← Equiv.Perm.lcm_cycleType, (Finset.mem_filter.mp hσ).2],
      Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [Finset.sum_congr rfl hfib]
  simp only [S, Equiv.Perm.card_of_cycleType]
  norm_num [Multiset.lcm_zero, Multiset.lcm_singleton, Nat.factorial]

/-- Concrete `[Nontrivial]` non-cyclic abelian witness: $m(C_2 \times C_2) = 5 / 2$. -/
theorem Group.invOrderSum_kleinFour :
    Monoid.invOrderSum (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 5 / 2 := by
  classical
  have hord : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2),
      orderOf x = if x = 1 then 1 else 2 := fun x ↦ by
    split_ifs with hx
    · rw [hx, orderOf_one]
    · refine orderOf_eq_prime ?_ hx
      rcases x with ⟨a, b⟩; rw [sq]; ext
      · simp only [Prod.fst_mul, Prod.fst_one, toAdd_mul, toAdd_one]; fin_cases a <;> decide
      · simp only [Prod.snd_mul, Prod.snd_one, toAdd_mul, toAdd_one]; fin_cases b <;> decide
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, Multiplicative.ofAdd 1} := by
    decide
  rw [Monoid.invOrderSum_eq_sum]
  simp_rw [hord]
  rw [Fintype.sum_prod_type, huniv, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
    Finset.sum_pair (by decide)]
  have hne1 :
      ((1 : Multiplicative (ZMod 2)), (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))) ≠ 1 := by
    decide
  have hne2 :
      ((Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)), (1 : Multiplicative (ZMod 2))) ≠ 1 := by
    decide
  have hne3 : ((Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)),
      (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))) ≠ 1 := by
    decide
  simp only [hne1, hne2, hne3, ↓reduceIte]
  norm_num

end ConcreteWitnesses
