module

public import PaperLib.GroupTheory.WreathProduct.SylowSymmetric
public import Mathlib.GroupTheory.Nilpotent

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.GroupTheory.Nilpotent.LowerCentralSeries

/-!
# Kaloujnine's Lower Central Series and Nilpotency Class Theorem

This module formalizes Kaloujnine's theorem determining the nilpotency class and lower central
series termination bound of the iterated cyclic permutation wreath products $W_{p, r}$ and of
arbitrary Sylow $p$-subgroups of symmetric groups $\mathrm{Sym}(\alpha)$ on sets of prime-power
cardinality $|\alpha| = p^r$. All results are proved under standard Lean axioms.

Starting from Philip Hall's relative lower-central-series commutator grading
$[\gamma_a(H), \gamma_b(H)] \le \gamma_{a + b + 1}(H)$
(`TauCeti.GroupTheory.Nilpotent.LowerCentralSeries`), we deduce the containment scaling law
$\gamma_r(K) \le \gamma_{(r + 1) m - 1}(H)$ whenever $K \le \gamma_{m - 1}(H)$ ($m \ge 1$). For a
prime $p$ and any base group $D$, we establish both halves of Kaloujnine's wreath recursion on
$W = D \wr_{\mathbb{Z}/p\mathbb{Z}} \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$:
1. **Upper bound via $p$-central shift-difference filtrations**: any normal descending $p$-central
   filtration of length $c \ge 1$ on $D$ lifts via iterated shift-difference operators on
   $(\mathbb{Z}/p\mathbb{Z}) \to \mathrm{im}(F_r \to D / F_{r + 1})$ to a normal descending
   $p$-central filtration of length $p c$ on $W$, yielding $\gamma_{p^{r - 1}}(W_{p, r}) = \{1\}$
   and nilpotency of $W_{p, r}$.
2. **Exact lower bound via iterated coordinate commutators**: starting from the `0`-th coordinate
   base element $\mathrm{inl}(\mu_0(d))$ and taking $p - 1$ commutators with the cyclic top
   generator produces an element in $\ker(\mathrm{rightHom}) \cap \gamma_{p - 1}(W)$ whose `0`-th
   coordinate is $d$, so evaluation at `0` maps $\mathrm{inl}^{-1}(\gamma_{p - 1}(W))$ surjectively
   onto $D$. Scaling along Hall's grading law yields $\gamma_{p^{r - 1} - 1}(W_{p, r}) \neq \{1\}$
   and hence $\mathrm{cl}(W_{p, r}) = p^{r - 1}$ for every $r \ge 1$.

Transporting along Sylow conjugacy and the faithful imprimitive embedding into
$\mathrm{Perm}(\mathrm{Fin}(p^r))$ transfers these bounds to every Sylow $p$-subgroup of
$\mathrm{Perm}(\alpha)$ when $|\alpha| = p^r$.

## Main definitions

- `PaperLib.PermutationWreathProduct.kaloujnineCommutator`: iterated commutator sequence in
  `TauCeti.PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)` starting at
  `SemidirectProduct.inl (Pi.mulSingle 0 d)` and taking successive commutators with the canonical
  generator of the cyclic top group.

## Main results

- `PaperLib.Subgroup.lowerCentralSeries_le_of_le_lowerCentralSeries`: scaling bound
  `K.lowerCentralSeries r ≤ H.lowerCentralSeries ((r + 1) * m - 1)` when `1 ≤ m` and
  `K ≤ H.lowerCentralSeries (m - 1)`.
- `PaperLib.PermutationWreathProduct.exists_pCentral_filtration_wreath`: inductive lifting of a
  normal `p`-central filtration of length `c ≥ 1` on `D` to one of length `p * c` on
  `TauCeti.PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)`.
- `PaperLib.PermutationWreathProduct.lowerCentralSeries_iteratedCyclicWreath_eq_bot`,
  `PaperLib.PermutationWreathProduct.instIsNilpotentIteratedCyclicWreath`: vanishing of the
  `p ^ (r - 1)`-th lower central series term of `iteratedCyclicWreath p r` (`1 ≤ r`) and
  unconditional nilpotency for all `r : ℕ`.
- `PaperLib.PermutationWreathProduct.kaloujnineCommutator_mem_and_eval`,
  `PaperLib.PermutationWreathProduct.map_evalZero_comap_inl_lowerCentralSeries_eq_top`,
  `PaperLib.PermutationWreathProduct.lowerCentralSeries_wreath_ne_bot`: support, surjective
  `0`-coordinate evaluation on `inl⁻¹(γ_{p - 1}(W))`, and nonvanishing of `γ_{p * c - 1}(W)` from
  `γ_{c - 1}(D) ≠ ⊥`.
- `PaperLib.PermutationWreathProduct.lowerCentralSeries_pred_iteratedCyclicWreath_ne_bot`,
  `PaperLib.PermutationWreathProduct.nilpotencyClass_iteratedCyclicWreath`: exact lower bound
  `γ_{p ^ (r - 1) - 1}(W_{p, r}) ≠ ⊥` and Kaloujnine's formula
  `Group.nilpotencyClass (iteratedCyclicWreath p r) = p ^ (r - 1)` for `1 ≤ r`.
- `PaperLib.PermutationWreathProduct.nonempty_mulEquiv_iteratedCyclicWreath_of_sylow_perm`,
  `PaperLib.PermutationWreathProduct.lowerCentralSeries_sylow_perm_pow_eq_bot`,
  `PaperLib.PermutationWreathProduct.nilpotencyClass_sylow_perm_pow`: isomorphism with `W_{p, r}`
  and exact nilpotency class `p ^ (r - 1)` for any Sylow `p`-subgroup of `Equiv.Perm α` when
  `Nat.card α = p ^ r`.
- `PaperLib.PermutationWreathProduct.nilpotencyClass_iteratedCyclicWreath_two_two`,
  `PaperLib.PermutationWreathProduct.nilpotencyClass_iteratedCyclicWreath_three_two`,
  `PaperLib.PermutationWreathProduct.nilpotencyClass_iteratedCyclicWreath_zero`: concrete positive
  witnesses (`cl(W_{2, 2}) = 2`, `cl(W_{3, 2}) = 3`) and sharpness of `1 ≤ r` at `r = 0`.

## References

- L. Kaloujnine, *La structure des $p$-groupes de Sylow des groupes symétriques finis*,
  Ann. Sci. ÉNS **65** (1948), 239–276, DOI: 10.24033/asens.961.
- J. D. P. Meldrum, *Wreath Products of Groups and Semigroups*, Longman, 1995.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics,
  Springer, 1996, DOI: 10.1007/978-1-4419-8594-1.
- D. Gorenstein, *Finite Groups*, AMS Chelsea Publishing, 2007, ISBN: 978-0-8218-4342-0.
* Stefanos Aivazidis, Maria Loukaki, *The $\mathcal{X}$-series of a $p$-group and complements of
  abelian subgroups*, arXiv:2212.02217 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

namespace PaperLib

/-! ### 1. Lower-Central-Series Scaling for Contained Subgroups -/

namespace Subgroup

open _root_.Subgroup

section LowerCentralScaling

variable {G : Type*} [Group G]

/-- If `K` is contained in the `(m - 1)`-th lower central series term of `H` with `1 ≤ m`, then for
every `r : ℕ`, `K.lowerCentralSeries r ≤ H.lowerCentralSeries ((r + 1) * m - 1)`. -/
theorem lowerCentralSeries_le_of_le_lowerCentralSeries {K H : Subgroup G} {m : ℕ} (hm : 1 ≤ m)
    (hKH : K ≤ H.lowerCentralSeries (m - 1)) (r : ℕ) :
    K.lowerCentralSeries r ≤ H.lowerCentralSeries ((r + 1) * m - 1) := by
  induction r with
  | zero => simpa using hKH
  | succ r ih =>
    rw [lowerCentralSeries_succ]
    have hpos : 1 ≤ (r + 1) * m := Nat.mul_pos (Nat.succ_pos r) hm
    have hmul : (r + 1 + 1) * m = (r + 1) * m + m := by ring
    have hidx : ((r + 1) * m - 1) + (m - 1) + 1 = (r + 1 + 1) * m - 1 := by
      rw [hmul]; omega
    exact (commutator_mono ih hKH).trans
      (hidx ▸ commutator_lowerCentralSeries_le H ((r + 1) * m - 1) (m - 1))

end LowerCentralScaling

end Subgroup

namespace PermutationWreathProduct

open _root_.TauCeti (PermutationWreathProduct)
open _root_.TauCeti.PermutationWreathProduct (mul_left inv_left)

/-! ### 2. Shift-Difference Operators and Kaloujnine's `p`-Central Filtration -/

section WreathCoordHelpers

private lemma conj_right_of_right_eq_one {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    {w : PermutationWreathProduct D Q X} (hw : w.right = 1)
    (g : PermutationWreathProduct D Q X) :
    (g * w * g⁻¹).right = 1 := by
  simp [hw]

private lemma conj_left_of_right_eq_one {D Q X : Type*} [Group D] [Group Q] [MulAction Q X]
    {w : PermutationWreathProduct D Q X} (hw : w.right = 1)
    (g : PermutationWreathProduct D Q X) (x : X) :
    (g * w * g⁻¹).left x = g.left x * w.left (g.right⁻¹ • x) * (g.left x)⁻¹ := by
  simp [mul_left, inv_left, hw]

private lemma commutatorElement_right_of_right_eq_one {D Q X : Type*} [Group D] [Group Q]
    [MulAction Q X] {w : PermutationWreathProduct D Q X} (hw : w.right = 1)
    (g : PermutationWreathProduct D Q X) :
    ⁅w, g⁆.right = 1 := by
  simp [commutatorElement_def, hw]

private lemma commutatorElement_left_of_right_eq_one {D Q X : Type*} [Group D] [Group Q]
    [MulAction Q X] {w : PermutationWreathProduct D Q X} (hw : w.right = 1)
    (g : PermutationWreathProduct D Q X) (x : X) :
    ⁅w, g⁆.left x = w.left x * (g.left x * (w.left (g.right⁻¹ • x))⁻¹ * (g.left x)⁻¹) := by
  rw [commutatorElement_def]
  simp [mul_left, inv_left, hw, mul_assoc]

private lemma multiplicative_zmod_inv_smul_eq {p : ℕ} (q : Multiplicative (ZMod p))
    (x : ZMod p) : q⁻¹ • x = x - q.toAdd := by
  change (q⁻¹).toAdd + x = x - q.toAdd
  rw [toAdd_inv]; ring

private lemma multiplicative_zmod_pow_self {p : ℕ} (q : Multiplicative (ZMod p)) :
    q ^ p = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero (ZMod p) p, zero_mul]

end WreathCoordHelpers

section ShiftDifference

variable {p : ℕ} {G₀ : Type*} [CommGroup G₀]

/-- Multiplicative shift-difference endomorphism `v ↦ (x ↦ v x * (v (x - 1))⁻¹)` on
`ZMod p → G₀` for a commutative group `G₀`. -/
private def shiftDiffHom : (ZMod p → G₀) →* (ZMod p → G₀) where
  toFun v x := v x * (v (x - 1))⁻¹
  map_one' := by ext; simp
  map_mul' u v := by ext x; simp only [Pi.mul_apply, mul_inv_rev]; ac_rfl

/-- Iterated shift-difference endomorphism `Δ ^ k` on `ZMod p → G₀`. -/
private def shiftDiffPowHom : ℕ → ((ZMod p → G₀) →* (ZMod p → G₀))
  | 0 => MonoidHom.id (ZMod p → G₀)
  | k + 1 => shiftDiffHom.comp (shiftDiffPowHom k)

/-- Coordinate shift endomorphism `v ↦ (x ↦ v (x - a))` on `ZMod p → G₀`. -/
private def shiftCoordHom (a : ZMod p) : (ZMod p → G₀) →* (ZMod p → G₀) where
  toFun v x := v (x - a)
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma shiftCoordHom_comm_shiftDiffPowHom (a : ZMod p) (k : ℕ) (v : ZMod p → G₀) :
    shiftCoordHom a (shiftDiffPowHom k v) = shiftDiffPowHom k (shiftCoordHom a v) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    have h1 : ∀ w : ZMod p → G₀, shiftCoordHom a (shiftDiffHom w) =
        shiftDiffHom (shiftCoordHom a w) := fun w ↦ funext fun x ↦ by
      simp only [shiftCoordHom, shiftDiffHom, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [show x - a - 1 = x - 1 - a by ring]
    exact (h1 _).trans (congrArg shiftDiffHom (ih v))

private lemma shiftCoordHom_mem_range_shiftDiffPowHom (a : ZMod p) {k : ℕ} {v : ZMod p → G₀}
    (hv : v ∈ (shiftDiffPowHom k).range) :
    shiftCoordHom a v ∈ (shiftDiffPowHom k).range := by
  obtain ⟨u, rfl⟩ := hv
  exact ⟨shiftCoordHom a u, (shiftCoordHom_comm_shiftDiffPowHom a k u).symm⟩

private lemma div_shift_natCast_eq_prod (v : ZMod p → G₀) (m : ℕ) (x : ZMod p) :
    v x * (v (x - (m : ZMod p)))⁻¹ =
      ∏ j ∈ Finset.range m, shiftCoordHom (j : ZMod p) (shiftDiffHom v) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp only [shiftCoordHom, shiftDiffHom, MonoidHom.coe_mk, OneHom.coe_mk,
      Nat.cast_add, Nat.cast_one, ← sub_sub]
    group

private lemma mul_inv_shift_mem_range_succ [NeZero p] {k : ℕ} {v : ZMod p → G₀}
    (hv : v ∈ (shiftDiffPowHom k).range) (a : ZMod p) :
    (fun x ↦ v x * (v (x - a))⁻¹) ∈ (shiftDiffPowHom (k + 1)).range := by
  obtain ⟨u, rfl⟩ := hv
  have heq : (fun x ↦ shiftDiffPowHom k u x * (shiftDiffPowHom k u (x - a))⁻¹) =
      ∏ j ∈ Finset.range a.val,
        shiftCoordHom (j : ZMod p) (shiftDiffPowHom (k + 1) u) := by
    funext x
    have hd := div_shift_natCast_eq_prod (shiftDiffPowHom k u) a.val x
    rw [ZMod.natCast_zmod_val] at hd
    rw [hd, Finset.prod_apply]
    rfl
  rw [heq]
  exact Subgroup.prod_mem _ fun j _ ↦
    shiftCoordHom_mem_range_shiftDiffPowHom (j : ZMod p) ⟨u, rfl⟩

private lemma val_sub_one_of_ne_zero [Fact p.Prime] {x : ZMod p} (hx : x ≠ 0) :
    (x - 1).val + 1 = x.val := by
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h)
  have hx_lt : x.val < p := ZMod.val_lt x
  have hcast : ((x.val - 1 : ℕ) : ZMod p) = x - 1 := by
    have h1 : ((x.val - 1 + 1 : ℕ) : ZMod p) = (x.val : ZMod p) := by congr 1; omega
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h1
    exact eq_sub_of_add_eq h1
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]; omega

private lemma val_neg_one_eq [hp : Fact p.Prime] : (-1 : ZMod p).val = p - 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hcast : ((p - 1 : ℕ) : ZMod p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    calc
      ((p - 1 : ℕ) : ZMod p) + 1 = (((p - 1) + 1 : ℕ) : ZMod p) := by norm_cast
      _ = (p : ZMod p) := by rw [Nat.sub_add_cancel hp.out.one_le]
      _ = 0 := CharP.cast_eq_zero (ZMod p) p
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma mem_range_shiftDiffPowHom_one_iff [hp : Fact p.Prime] (v : ZMod p → G₀) :
    v ∈ (shiftDiffPowHom (p := p) (G₀ := G₀) 1).range ↔ ∏ x : ZMod p, v x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    change (∏ x : ZMod p, u x * (u (x - 1))⁻¹) = 1
    have hshift : (∏ x : ZMod p, u (x - 1)) = ∏ x : ZMod p, u x :=
      Equiv.prod_comp (Equiv.subRight (1 : ZMod p)) u
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hshift, mul_inv_cancel]
  · intro hprod
    refine ⟨fun x ↦ ∏ j ∈ Finset.range (x.val + 1), v (j : ZMod p), funext fun x ↦ ?_⟩
    change (∏ j ∈ Finset.range (x.val + 1), v (j : ZMod p)) *
      (∏ j ∈ Finset.range ((x - 1).val + 1), v (j : ZMod p))⁻¹ = v x
    by_cases hx : x = 0
    · subst hx
      have hm1 : ((0 : ZMod p) - 1).val + 1 = p := by
        rw [zero_sub, val_neg_one_eq]; exact Nat.sub_add_cancel hp.out.one_le
      have hrange_p : ∏ j ∈ Finset.range p, v (j : ZMod p) = ∏ y : ZMod p, v y := by
        rcases p with _ | n
        · exact (hp.out.ne_zero rfl).elim
        · rw [← Fin.prod_univ_eq_prod_range (fun j ↦ v (j : ZMod (n + 1))) (n + 1)]
          exact Finset.prod_congr rfl fun y _ ↦ congrArg v (Fin.cast_val_eq_self y)
      rw [ZMod.val_zero, Finset.prod_range_one, Nat.cast_zero, hm1, hrange_p, hprod, inv_one,
        mul_one]
    · rw [val_sub_one_of_ne_zero hx, Finset.prod_range_succ, ZMod.natCast_zmod_val,
        mul_comm _ (v x), mul_inv_cancel_right]

private lemma shiftDiffPowHom_eq_prod_choose (k : ℕ) (v : ZMod p → G₀) (x : ZMod p) :
    shiftDiffPowHom k v x =
      ∏ i ∈ Finset.range (k + 1),
        v (x - (i : ZMod p)) ^ ((-1 : ℤ) ^ i * (k.choose i : ℤ)) := by
  induction k generalizing x with
  | zero => simp [shiftDiffPowHom]
  | succ k ih =>
    change shiftDiffPowHom k v x * (shiftDiffPowHom k v (x - 1))⁻¹ = _
    rw [ih x, ih (x - 1), ← Finset.prod_inv_distrib]
    have hleft :
        (∏ i ∈ Finset.range (k + 1),
          v (x - (i : ZMod p)) ^ ((-1 : ℤ) ^ i * (k.choose i : ℤ))) =
        ∏ i ∈ Finset.range (k + 2),
          v (x - (i : ZMod p)) ^ ((-1 : ℤ) ^ i * (k.choose i : ℤ)) := by
      rw [Finset.prod_range_succ _ (k + 1), Nat.choose_succ_self, Nat.cast_zero, mul_zero,
        zpow_zero, mul_one]
    let g : ℕ → G₀ := fun i ↦
      if i = 0 then 1 else v (x - (i : ZMod p)) ^ ((-1 : ℤ) ^ i * (k.choose (i - 1) : ℤ))
    have hright :
        (∏ j ∈ Finset.range (k + 1),
          (v (x - 1 - (j : ZMod p)) ^ ((-1 : ℤ) ^ j * (k.choose j : ℤ)))⁻¹) =
        ∏ i ∈ Finset.range (k + 2), g i := by
      rw [Finset.prod_range_succ' g (k + 1)]
      simp only [g, ↓reduceIte, mul_one, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_sub_cancel]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← zpow_neg, show x - 1 - (j : ZMod p) = x - ((j + 1 : ℕ) : ZMod p) by push_cast; ring,
        show -((-1 : ℤ) ^ j * (k.choose j : ℤ)) = (-1 : ℤ) ^ (j + 1) * (k.choose j : ℤ) by
          rw [pow_succ]; ring]
    rw [hleft, hright, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases i with _ | j
    · simp [g]
    · simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        ← zpow_add, Nat.choose_succ_succ k j]
      congr 1; push_cast; ring

private lemma zpow_eq_one_of_dvd_of_pow_eq_one {a : G₀} (ha : a ^ p = 1) {z : ℤ}
    (hz : (p : ℤ) ∣ z) : a ^ z = 1 := by
  obtain ⟨q, rfl⟩ := hz
  rw [zpow_mul, zpow_natCast, ha, one_zpow]

private lemma range_shiftDiffPowHom_prime_eq_bot [hp : Fact p.Prime]
    (hexp : ∀ a : G₀, a ^ p = 1) :
    (shiftDiffPowHom (p := p) (G₀ := G₀) p).range = ⊥ := by
  suffices h1 : shiftDiffPowHom (p := p) (G₀ := G₀) p = 1 by rw [h1, MonoidHom.range_one]
  refine MonoidHom.ext fun v ↦ funext fun x ↦ ?_
  rw [MonoidHom.one_apply, Pi.one_apply, shiftDiffPowHom_eq_prod_choose,
    Finset.prod_range_succ _ p]
  have hrange : Finset.range p = Finset.range ((p - 1) + 1) :=
    congrArg Finset.range (Nat.sub_add_cancel hp.out.one_le).symm
  rw [hrange, Finset.prod_range_succ']
  have hmid :
      (∏ j ∈ Finset.range (p - 1),
        v (x - ((j + 1 : ℕ) : ZMod p)) ^
          ((-1 : ℤ) ^ (j + 1) * (p.choose (j + 1) : ℤ))) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hdvd : p ∣ p.choose (j + 1) := hp.out.dvd_choose_self (by omega) (by omega)
    exact zpow_eq_one_of_dvd_of_pow_eq_one (hexp _)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdvd) _)
  rw [hmid, one_mul, Nat.cast_zero, sub_zero, pow_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, zpow_one, CharP.cast_eq_zero (ZMod p) p, sub_zero, Nat.choose_self, Nat.cast_one,
    mul_one, ← zpow_one_add]
  refine zpow_eq_one_of_dvd_of_pow_eq_one (hexp (v x)) ?_
  rcases hp.out.eq_two_or_odd with rfl | hodd
  · exact ⟨1, by norm_num⟩
  · rw [(Nat.odd_iff.mpr hodd).neg_one_pow]; exact ⟨0, by norm_num⟩

end ShiftDifference

section PCentralFiltration

variable {D : Type*} [Group D] {p : ℕ} [hp : Fact p.Prime]

/-- Base-level subgroup `{ w : W | w.right = 1 ∧ ∀ x, w.left x ∈ H }` associated to `H ≤ D`. -/
private def wreathBaseLevel (H : Subgroup D) :
    Subgroup (PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)) where
  carrier := { w | w.right = 1 ∧ ∀ x, w.left x ∈ H }
  one_mem' := ⟨rfl, fun _ ↦ H.one_mem⟩
  mul_mem' ha hb :=
    ⟨by simp [ha.1, hb.1], fun x ↦ by simp [mul_left, ha.1, H.mul_mem (ha.2 x) (hb.2 x)]⟩
  inv_mem' ha := ⟨by simp [ha.1], fun x ↦ by simp [inv_left, ha.1, H.inv_mem (ha.2 x)]⟩

private lemma central_commGroup_subquotient {H N : Subgroup D} [N.Normal]
    (hcomm : ⁅H, ⊤⁆ ≤ N) :
    ∀ {d}, d ∈ H → ∀ z : D ⧸ N, Commute (QuotientGroup.mk' N d) z := by
  intro d hd z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement (QuotientGroup.mk' N) d g,
    ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  exact hcomm (Subgroup.commutator_mem_commutator hd (Subgroup.mem_top g))

@[instance_reducible]
private def subquotCommGroup {H N : Subgroup D} [N.Normal] (hcomm : ⁅H, ⊤⁆ ≤ N) :
    CommGroup (H.map (QuotientGroup.mk' N)) :=
  { (inferInstance : Group (H.map (QuotientGroup.mk' N))) with
    mul_comm := fun ⟨_, d₁, hd₁, h₁⟩ ⟨y₂, _⟩ ↦
      Subtype.ext (h₁ ▸ (central_commGroup_subquotient hcomm hd₁ y₂).eq) }

private def wreathLevelProj (H N : Subgroup D) [N.Normal] :
    wreathBaseLevel (p := p) H →* (ZMod p → H.map (QuotientGroup.mk' N)) where
  toFun w x := ⟨QuotientGroup.mk' N (w.val.left x), Subgroup.mem_map_of_mem _ (w.property.2 x)⟩
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_left, a.property.1]

private def wreathDiffSubgroup {H N : Subgroup D} [N.Normal] (hcomm : ⁅H, ⊤⁆ ≤ N) (k : ℕ) :
    Subgroup (PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)) :=
  let _ : CommGroup (H.map (QuotientGroup.mk' N)) := subquotCommGroup hcomm
  ((shiftDiffPowHom (p := p) (G₀ := H.map (QuotientGroup.mk' N)) k).range.comap
    (wreathLevelProj H N)).map (wreathBaseLevel H).subtype

private lemma wreathDiffSubgroup_zero {H N : Subgroup D} [N.Normal] (hcomm : ⁅H, ⊤⁆ ≤ N) :
    wreathDiffSubgroup (p := p) hcomm 0 = wreathBaseLevel H := by
  let _ : CommGroup (H.map (QuotientGroup.mk' N)) := subquotCommGroup hcomm
  ext w
  exact ⟨fun ⟨⟨_, hu⟩, _, rfl⟩ ↦ hu, fun hw ↦ ⟨⟨w, hw⟩, ⟨wreathLevelProj H N ⟨w, hw⟩, rfl⟩, rfl⟩⟩

private lemma wreathDiffSubgroup_prime_le {H N : Subgroup D} [N.Normal] (hcomm : ⁅H, ⊤⁆ ≤ N)
    (hpow : ∀ d ∈ H, d ^ p ∈ N) :
    wreathDiffSubgroup (p := p) hcomm p ≤ wreathBaseLevel N := by
  let _ : CommGroup (H.map (QuotientGroup.mk' N)) := subquotCommGroup hcomm
  have hexp : ∀ a : H.map (QuotientGroup.mk' N), a ^ p = 1 := by
    rintro ⟨_, d, hd, rfl⟩
    apply Subtype.ext
    change (QuotientGroup.mk' N d) ^ p = 1
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hpow d hd
  rintro _ ⟨⟨w, hw⟩, hmem, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, range_shiftDiffPowHom_prime_eq_bot hexp,
    Subgroup.mem_bot] at hmem
  refine ⟨hw.1, fun x ↦ ?_⟩
  have hx : QuotientGroup.mk' N (w.left x) = 1 := congrArg (fun v ↦ (v x).val) hmem
  rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at hx

private lemma wreathDiffSubgroup_normal {H N : Subgroup D} [hH : H.Normal] [N.Normal]
    (hcomm : ⁅H, ⊤⁆ ≤ N) (k : ℕ) :
    (wreathDiffSubgroup (p := p) hcomm k).Normal := by
  let _ : CommGroup (H.map (QuotientGroup.mk' N)) := subquotCommGroup hcomm
  refine ⟨fun z hz g ↦ ?_⟩
  rcases hz with ⟨⟨w, hw⟩, hv, rfl⟩
  have hcb : g * w * g⁻¹ ∈ wreathBaseLevel H :=
    ⟨conj_right_of_right_eq_one hw.1 g, fun x ↦
      conj_left_of_right_eq_one hw.1 g x ▸ hH.conj_mem _ (hw.2 _) (g.left x)⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap] at hv
  refine ⟨⟨g * w * g⁻¹, hcb⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  have hproj : wreathLevelProj H N ⟨g * w * g⁻¹, hcb⟩ =
      shiftCoordHom g.right.toAdd (wreathLevelProj H N ⟨w, hw⟩) := funext fun x ↦ Subtype.ext <| by
    change QuotientGroup.mk' N ((g * w * g⁻¹).left x) =
      QuotientGroup.mk' N (w.left (x - g.right.toAdd))
    rw [conj_left_of_right_eq_one hw.1 g x, map_mul, map_mul, map_inv,
      ← multiplicative_zmod_inv_smul_eq,
      (central_commGroup_subquotient hcomm (hw.2 _) (QuotientGroup.mk' N (g.left x))).symm.eq,
      mul_inv_cancel_right]
  rw [hproj]
  exact shiftCoordHom_mem_range_shiftDiffPowHom g.right.toAdd hv

private lemma wreathDiffSubgroup_comm {H N : Subgroup D} [hH : H.Normal] [N.Normal]
    (hcomm : ⁅H, ⊤⁆ ≤ N) (k : ℕ) :
    ⁅wreathDiffSubgroup (p := p) hcomm k, ⊤⁆ ≤ wreathDiffSubgroup (p := p) hcomm (k + 1) := by
  let _ : CommGroup (H.map (QuotientGroup.mk' N)) := subquotCommGroup hcomm
  refine Subgroup.commutator_le.mpr fun z hz g _ ↦ ?_
  rcases hz with ⟨⟨w, hw⟩, hv, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap] at hv
  have hcb : ⁅w, g⁆ ∈ wreathBaseLevel H :=
    ⟨commutatorElement_right_of_right_eq_one hw.1 g, fun x ↦
      commutatorElement_left_of_right_eq_one hw.1 g x ▸ H.mul_mem (hw.2 x)
        (hH.conj_mem _ (H.inv_mem (hw.2 _)) (g.left x))⟩
  refine ⟨⟨⁅w, g⁆, hcb⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  have hproj : wreathLevelProj H N ⟨⁅w, g⁆, hcb⟩ = fun x ↦ wreathLevelProj H N ⟨w, hw⟩ x *
      (wreathLevelProj H N ⟨w, hw⟩ (x - g.right.toAdd))⁻¹ := funext fun x ↦ Subtype.ext <| by
    change QuotientGroup.mk' N (⁅w, g⁆.left x) =
      QuotientGroup.mk' N (w.left x) * (QuotientGroup.mk' N (w.left (x - g.right.toAdd)))⁻¹
    rw [commutatorElement_left_of_right_eq_one hw.1 g x, map_mul, map_mul, map_mul, map_inv,
      map_inv, ← multiplicative_zmod_inv_smul_eq,
      (central_commGroup_subquotient hcomm (hw.2 _)
        (QuotientGroup.mk' N (g.left x))).inv_left.symm.eq, mul_inv_cancel_right]
  rw [hproj]
  exact mul_inv_shift_mem_range_succ hv g.right.toAdd

private lemma wreathDiffSubgroup_pow {H N : Subgroup D} [N.Normal] (hcomm : ⁅H, ⊤⁆ ≤ N)
    (hpow : ∀ d ∈ H, d ^ p ∈ N) (k : ℕ)
    {w : PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)}
    (hw : w ∈ wreathDiffSubgroup (p := p) hcomm k) :
    w ^ p ∈ wreathDiffSubgroup (p := p) hcomm (k + 1) := by
  let _ : CommGroup (H.map (QuotientGroup.mk' N)) := subquotCommGroup hcomm
  rcases hw with ⟨⟨w, hw⟩, -, rfl⟩
  have hw_inl : SemidirectProduct.inl w.left = w := SemidirectProduct.ext rfl hw.1.symm
  have hlp : ∀ x, (w ^ p).left x = w.left x ^ p := fun x ↦ by rw [← hw_inl, ← map_pow]; rfl
  have hpb : w ^ p ∈ wreathBaseLevel H :=
    ⟨by rw [← hw_inl, ← map_pow]; rfl, fun x ↦ hlp x ▸ H.pow_mem (hw.2 x) p⟩
  refine ⟨⟨w ^ p, hpb⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  have h1 : wreathLevelProj H N ⟨w ^ p, hpb⟩ = 1 := funext fun x ↦ Subtype.ext <| by
    change QuotientGroup.mk' N ((w ^ p).left x) = 1
    rw [hlp x, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hpow (w.left x) (hw.2 x)
  rw [h1]
  exact Subgroup.one_mem _

/-- **Kaloujnine's inductive `p`-central filtration step**: if `D` admits a normal filtration
`F : ℕ → Subgroup D` of length `c ≥ 1` with `F 0 = ⊤`, `F c = ⊥`, `⁅F r, ⊤⁆ ≤ F (r + 1)`, and
`d ^ p ∈ F (r + 1)` for all `r < c` and `d ∈ F r`, then the cyclic permutation wreath product
`PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)` admits an analogous normal
filtration `F'` of length `p * c`. -/
theorem exists_pCentral_filtration_wreath {c : ℕ} (hc : 1 ≤ c) {F : ℕ → Subgroup D}
    (hF0 : F 0 = ⊤) (hFc : F c = ⊥) (hF_norm : ∀ r, (F r).Normal)
    (hF_comm : ∀ r < c, ⁅F r, ⊤⁆ ≤ F (r + 1))
    (hF_pow : ∀ r < c, ∀ d ∈ F r, d ^ p ∈ F (r + 1)) :
    ∃ F' : ℕ → Subgroup (PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)),
      F' 0 = ⊤ ∧ F' (p * c) = ⊥ ∧ (∀ m, (F' m).Normal) ∧
      (∀ m < p * c, ⁅F' m, ⊤⁆ ≤ F' (m + 1)) ∧
      ∀ m < p * c, ∀ w ∈ F' m, w ^ p ∈ F' (m + 1) := by
  let W := PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)
  have hp_pos : 0 < p := hp.out.pos
  let bSub : ∀ {r} (hr : r < c), ℕ → Subgroup W := fun {r} hr k ↦
    let _ := hF_norm (r + 1)
    wreathDiffSubgroup (p := p) (hF_comm r hr) k
  let F' : ℕ → Subgroup W := fun m ↦
    if m = 0 then ⊤
    else if hm : m < p * c then bSub (Nat.div_lt_of_lt_mul hm) (m % p)
    else ⊥
  have hF'pc : F' (p * c) = ⊥ := by
    simp [F', Nat.mul_ne_zero hp.out.ne_zero (Nat.pos_iff_ne_zero.mp hc)]
  have h0_step : ⁅(⊤ : Subgroup W), ⊤⁆ ≤ F' 1 ∧ ∀ w : W, w ^ p ∈ F' 1 := by
    let _ := hF_norm 1
    let _ : CommGroup ((F 0).map (QuotientGroup.mk' (F 1))) := subquotCommGroup (hF_comm 0 hc)
    let _ : CommGroup (D ⧸ F 1) :=
      { (inferInstance : Group (D ⧸ F 1)) with
        mul_comm := fun a b ↦ by
          obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective (F 1) a
          exact (central_commGroup_subquotient (hF_comm 0 hc) (hF0 ▸ Subgroup.mem_top d) b).eq }
    let augTopHom : W →* (D ⧸ F 1) × Multiplicative (ZMod p) :=
      { toFun := fun w ↦ (∏ x : ZMod p, QuotientGroup.mk' (F 1) (w.left x), w.right)
        map_one' := by simp
        map_mul' := fun a b ↦ Prod.ext (by
          have hmul_ab := mul_left a b
          change ∏ x : ZMod p, QuotientGroup.mk' (F 1) ((a * b).left x) =
            (∏ x : ZMod p, QuotientGroup.mk' (F 1) (a.left x)) *
              ∏ x : ZMod p, QuotientGroup.mk' (F 1) (b.left x)
          simp_rw [hmul_ab, map_mul, Finset.prod_mul_distrib]
          congr 1
          exact Equiv.prod_comp (MulAction.toPerm a.right⁻¹)
            (fun x ↦ QuotientGroup.mk' (F 1) (b.left x))) rfl }
    have h1_lt : 1 < p * c := lt_of_lt_of_le hp.out.one_lt (by simpa using Nat.mul_le_mul_left p hc)
    have hker_le : augTopHom.ker ≤ F' 1 := fun w hw ↦ by
      rcases Prod.ext_iff.mp (MonoidHom.mem_ker.mp hw) with ⟨hprod, hright⟩
      have h1_div : 1 / p = 0 := Nat.div_eq_zero_iff.mpr (.inr hp.out.one_lt)
      have hF'1 : F' 1 = bSub hc 1 := by
        have hr1 : 1 / p < c := Nat.div_lt_of_lt_mul h1_lt
        have hdef : F' 1 = bSub hr1 (1 % p) := by simp [F', h1_lt]
        rw [hdef, Nat.mod_eq_of_lt hp.out.two_le]; clear hdef
        revert hr1; rw [h1_div]; intro _; rfl
      have hwb : w ∈ wreathBaseLevel (F 0) := ⟨hright, fun _ ↦ hF0 ▸ Subgroup.mem_top _⟩
      rw [hF'1]
      refine ⟨⟨w, hwb⟩, (mem_range_shiftDiffPowHom_one_iff _).mpr (Subtype.ext ?_), rfl⟩
      exact (map_prod ((F 0).map (QuotientGroup.mk' (F 1))).subtype _ _).trans hprod
    refine ⟨Subgroup.commutator_le.mpr fun w _ g _ ↦ hker_le ?_, fun w ↦ hker_le ?_⟩
    · rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _
    · rw [MonoidHom.mem_ker, map_pow]
      refine Prod.ext ?_ (multiplicative_zmod_pow_self w.right)
      obtain ⟨d, hd⟩ :=
        QuotientGroup.mk'_surjective (F 1) (∏ x : ZMod p, QuotientGroup.mk' (F 1) (w.left x))
      change (∏ x : ZMod p, QuotientGroup.mk' (F 1) (w.left x)) ^ p = 1
      rw [← hd, ← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hF_pow 0 hc d (hF0 ▸ Subgroup.mem_top d)
  have hbSub_succ_le : ∀ {m : ℕ} (hm : m < p * c),
      bSub (Nat.div_lt_of_lt_mul hm) (m % p + 1) ≤ F' (m + 1) := by
    intro m hm
    set hr : m / p < c := Nat.div_lt_of_lt_mul hm
    have hmod_lt : m % p < p := Nat.mod_lt m hp_pos
    have hdiv_mod : p * (m / p) + m % p = m := Nat.div_add_mod m p
    by_cases hk : m % p + 1 < p
    · have hm1_lt : m + 1 < p * c := by
        have hp_le : p * (m / p) + p ≤ p * c := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left p hr
        omega
      have h1 : (m % p + 1) + (m / p) * p = m + 1 := by rw [mul_comm]; omega
      have hdiv_eq : (m + 1) / p = m / p := by
        rw [← h1, Nat.add_mul_div_right _ _ hp_pos, Nat.div_eq_zero_iff.mpr (.inr hk), zero_add]
      have hmod_eq : (m + 1) % p = m % p + 1 := by
        rw [← h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
      have hr' : (m + 1) / p < c := Nat.div_lt_of_lt_mul hm1_lt
      have hF'm1 : F' (m + 1) = bSub hr' ((m + 1) % p) := by simp [F', hm1_lt]
      rw [hF'm1]; clear hF'm1
      revert hr'; rw [hdiv_eq, hmod_eq]; intro _; exact le_rfl
    · have hk_eq : m % p + 1 = p := by omega
      have hm1_eq : m + 1 = p * (m / p + 1) := by rw [mul_add, mul_one]; omega
      let _ := hF_norm (m / p + 1)
      by_cases hm1_lt : m + 1 < p * c
      · have hdiv_eq : (m + 1) / p = m / p + 1 := by rw [hm1_eq, Nat.mul_div_right _ hp_pos]
        have hmod_eq : (m + 1) % p = 0 := by rw [hm1_eq, Nat.mul_mod_right]
        have hr1 : (m + 1) / p < c := Nat.div_lt_of_lt_mul hm1_lt
        have hF'm1 : F' (m + 1) = bSub hr1 ((m + 1) % p) := by simp [F', hm1_lt]
        let _ := hF_norm ((m + 1) / p + 1)
        rw [hF'm1, hmod_eq, show bSub hr1 0 = wreathBaseLevel (F ((m + 1) / p)) from
          wreathDiffSubgroup_zero _, hdiv_eq, hk_eq]
        exact wreathDiffSubgroup_prime_le (hF_comm _ hr) (hF_pow _ hr)
      · have hm1_pc : m + 1 = p * c := by
          have := hm1_eq ▸ Nat.mul_le_mul_left p (hr : m / p + 1 ≤ c); omega
        have hr_c : m / p + 1 = c := Nat.eq_of_mul_eq_mul_left hp_pos (hm1_eq.symm.trans hm1_pc)
        rw [hm1_pc, hF'pc, hk_eq]
        refine (wreathDiffSubgroup_prime_le (hF_comm _ hr) (hF_pow _ hr)).trans
          fun w hw ↦ Subgroup.mem_bot.mpr ?_
        rw [hr_c] at hw
        exact SemidirectProduct.ext (funext fun x ↦ Subgroup.mem_bot.mp (hFc ▸ hw.2 x)) hw.1
  refine ⟨F', by simp [F'], hF'pc, fun m ↦ ?_, fun m hm ↦ ?_, fun m hm w hw ↦ ?_⟩
  · dsimp only [F']
    split_ifs with hm0 hm
    · infer_instance
    · let _ := hF_norm (m / p)
      let _ := hF_norm (m / p + 1)
      exact wreathDiffSubgroup_normal (hF_comm _ (Nat.div_lt_of_lt_mul hm)) _
    · infer_instance
  · by_cases hm0 : m = 0
    · subst hm0; simpa [F'] using h0_step.1
    · simp only [F', hm0, hm, ↓reduceDIte, ↓reduceIte]
      let _ := hF_norm (m / p)
      let _ := hF_norm (m / p + 1)
      exact (wreathDiffSubgroup_comm (hF_comm _ (Nat.div_lt_of_lt_mul hm)) _).trans
        (hbSub_succ_le hm)
  · by_cases hm0 : m = 0
    · subst hm0; exact h0_step.2 w
    · simp only [F', hm0, hm, ↓reduceDIte, ↓reduceIte] at hw
      let _ := hF_norm (m / p + 1)
      exact hbSub_succ_le hm
        (wreathDiffSubgroup_pow (hF_comm _ (Nat.div_lt_of_lt_mul hm))
          (hF_pow _ (Nat.div_lt_of_lt_mul hm)) _ hw)

end PCentralFiltration

section IteratedUpperBound

private lemma iteratedCyclicWreath_one_eq_bot_step {p : ℕ} [Fact p.Prime] :
    (∀ a b : iteratedCyclicWreath p 1, ⁅a, b⁆ = 1) ∧
      ∀ w : iteratedCyclicWreath p 1, w ^ p = 1 := by
  have hcard : Fintype.card (iteratedCyclicWreath p 1) = p := by
    rw [card_iteratedCyclicWreath_geom_sum, Finset.sum_range_one, pow_zero, pow_one]
  have hncard : Nat.card (iteratedCyclicWreath p 1) = p :=
    (Nat.card_eq_fintype_card).trans hcard
  let _ : IsCyclic (iteratedCyclicWreath p 1) := isCyclic_of_prime_card hncard
  refine ⟨fun a b ↦ ?_, fun w ↦
    (congrArg (w ^ ·) hcard.symm).trans pow_card_eq_one⟩
  rw [commutatorElement_eq_one_iff_commute]
  exact Std.Commutative.comm a b

private lemma exists_pCentral_filtration_iteratedCyclicWreath {p : ℕ} [hp : Fact p.Prime] :
    ∀ {r : ℕ}, 1 ≤ r →
      ∃ F : ℕ → Subgroup (iteratedCyclicWreath p r),
        F 0 = ⊤ ∧ F (p ^ (r - 1)) = ⊥ ∧ (∀ m, (F m).Normal) ∧
        (∀ m < p ^ (r - 1), ⁅F m, ⊤⁆ ≤ F (m + 1)) ∧
        ∀ m < p ^ (r - 1), ∀ w ∈ F m, w ^ p ∈ F (m + 1) := by
  intro r hr
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction k with
  | zero =>
    let F : ℕ → Subgroup (iteratedCyclicWreath p 1) := fun m ↦ if m = 0 then ⊤ else ⊥
    refine ⟨F, rfl, by simp [F], fun m ↦ ?_, fun m hm ↦ ?_, fun m hm w _ ↦ ?_⟩
    · dsimp only [F]; split_ifs <;> infer_instance
    · obtain rfl : m = 0 := by simpa using hm
      change ⁅(⊤ : Subgroup (iteratedCyclicWreath p 1)), ⊤⁆ ≤ ⊥
      exact Subgroup.commutator_le.mpr fun a _ b _ ↦
        Subgroup.mem_bot.mpr (iteratedCyclicWreath_one_eq_bot_step.1 a b)
    · obtain rfl : m = 0 := by simpa using hm
      exact Subgroup.mem_bot.mpr (iteratedCyclicWreath_one_eq_bot_step.2 w)
  | succ k ih =>
    obtain ⟨F, hF0, hFc, hF_norm, hF_comm, hF_pow⟩ := ih
    obtain ⟨F', hF'0, hF'pc, hF'_norm, hF'_comm, hF'_pow⟩ :=
      exists_pCentral_filtration_wreath (Nat.one_le_pow k p hp.out.pos) hF0 hFc hF_norm hF_comm
        hF_pow
    rw [← pow_succ' p k] at *
    exact ⟨F', hF'0, hF'pc, hF'_norm, hF'_comm, hF'_pow⟩

/-- For any prime `p` and depth `r ≥ 1`, the `p ^ (r - 1)`-th term of the lower central series of
`iteratedCyclicWreath p r` is trivial. -/
theorem lowerCentralSeries_iteratedCyclicWreath_eq_bot {p : ℕ} [Fact p.Prime] {r : ℕ}
    (hr : 1 ≤ r) :
    (⊤ : Subgroup (iteratedCyclicWreath p r)).lowerCentralSeries (p ^ (r - 1)) = ⊥ := by
  obtain ⟨F, hF0, hFc, -, hF_comm, -⟩ :=
    exists_pCentral_filtration_iteratedCyclicWreath (p := p) hr
  have hle : ∀ m ≤ p ^ (r - 1),
      (⊤ : Subgroup (iteratedCyclicWreath p r)).lowerCentralSeries m ≤ F m := by
    intro m hm
    induction m with
    | zero => simp [hF0]
    | succ m ih =>
      rw [Subgroup.lowerCentralSeries_succ]
      exact (Subgroup.commutator_mono_left (ih (Nat.le_of_succ_le hm))).trans (hF_comm m hm)
  exact le_bot_iff.mp (hFc ▸ hle (p ^ (r - 1)) le_rfl)

/-- Every iterated cyclic permutation wreath product `iteratedCyclicWreath p r` for prime `p` is
nilpotent. -/
instance instIsNilpotentIteratedCyclicWreath (p : ℕ) [Fact p.Prime] (r : ℕ) :
    Group.IsNilpotent (iteratedCyclicWreath p r) := by
  rcases r with _ | k
  · have : Subsingleton (iteratedCyclicWreath p 0) := by
      rw [iteratedCyclicWreath_zero]; infer_instance
    exact Group.isNilpotent_of_subsingleton
  · exact Subgroup.nilpotent_iff_lowerCentralSeries.mpr
      ⟨p ^ k, lowerCentralSeries_iteratedCyclicWreath_eq_bot (p := p) (Nat.succ_pos k)⟩

end IteratedUpperBound

/-! ### 3. Iterated Coordinate Commutators and Kaloujnine's Nilpotency Class Theorem -/

section LowerBoundAndClass

/-- Iterated commutator sequence in
`PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)` starting at the `0`-th coordinate
base element `SemidirectProduct.inl (Pi.mulSingle 0 d)` and taking successive commutators with the
canonical generator `SemidirectProduct.inr (Multiplicative.ofAdd 1)` of the cyclic top group. -/
@[expose] def kaloujnineCommutator {D : Type*} [Group D] (p : ℕ) [NeZero p] :
    ℕ → D → PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)
  | 0, d => SemidirectProduct.inl (Pi.mulSingle (0 : ZMod p) d)
  | k + 1, d =>
    ⁅kaloujnineCommutator p k d, SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))⁆

@[simp, grind =]
theorem kaloujnineCommutator_zero {D : Type*} [Group D] (p : ℕ) [NeZero p] (d : D) :
    kaloujnineCommutator p 0 d = SemidirectProduct.inl (Pi.mulSingle (0 : ZMod p) d) := by
  simp only [kaloujnineCommutator]

@[simp, grind =]
theorem kaloujnineCommutator_succ {D : Type*} [Group D] (p : ℕ) [NeZero p] (k : ℕ) (d : D) :
    kaloujnineCommutator p (k + 1) d =
      ⁅kaloujnineCommutator p k d, SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))⁆ := by
  simp only [kaloujnineCommutator]

/-- Support, base-group membership, lower-central-series depth, and `0`-coordinate evaluation of
`kaloujnineCommutator p k d` for all `k ≤ p - 1`. -/
theorem kaloujnineCommutator_mem_and_eval {D : Type*} [Group D] {p : ℕ} [Fact p.Prime]
    (d : D) {k : ℕ} (hk : k ≤ p - 1) :
    (kaloujnineCommutator p k d).right = 1 ∧
      kaloujnineCommutator p k d ∈
        (⊤ : Subgroup
          (PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p))).lowerCentralSeries k ∧
      (∀ x : ZMod p, k < x.val → (kaloujnineCommutator p k d).left x = 1) ∧
      (kaloujnineCommutator p k d).left 0 = d := by
  induction k with
  | zero =>
    refine ⟨rfl, Subgroup.mem_top _, fun x hx ↦ ?_, by simp⟩
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
    exact Pi.mulSingle_eq_of_ne (M := fun _ : ZMod p ↦ D) hx0 d
  | succ k ih =>
    obtain ⟨hu_right, hlcs, hsupp, heval0⟩ := ih (Nat.le_of_succ_le hk)
    let u := kaloujnineCommutator p k d
    let σ : PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p) :=
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod p))
    have hstep_left : ∀ x : ZMod p, ⁅u, σ⁆.left x = u.left x * (u.left (x - 1))⁻¹ := fun x ↦ by
      have hsmul : σ.right⁻¹ • x = x - 1 := by
        change (Multiplicative.ofAdd (1 : ZMod p))⁻¹ • x = x - 1
        rw [multiplicative_zmod_inv_smul_eq, toAdd_ofAdd]
      rw [commutatorElement_left_of_right_eq_one hu_right σ x, hsmul]
      simp only [σ, SemidirectProduct.left_inr, Pi.one_apply, one_mul, inv_one, mul_one]
      rfl
    refine ⟨commutatorElement_right_of_right_eq_one hu_right σ,
      Subgroup.commutator_mem_commutator hlcs (Subgroup.mem_top σ), fun x hx ↦ ?_, ?_⟩
    · change ⁅u, σ⁆.left x = 1
      have hx_ne : x ≠ 0 := fun h ↦ by simp [h] at hx
      have hval_sub : (x - 1).val + 1 = x.val := val_sub_one_of_ne_zero hx_ne
      rw [hstep_left x, hsupp x (by omega), hsupp (x - 1) (by omega), inv_one, mul_one]
    · change ⁅u, σ⁆.left 0 = d
      have hm1 : ((0 : ZMod p) - 1).val = p - 1 := by rw [zero_sub, val_neg_one_eq]
      rw [hstep_left 0, heval0, hsupp (0 - 1) (by omega), inv_one, mul_one]

/-- Evaluation at `0 : ZMod p` maps the preimage `inl⁻¹(γ_{p - 1}(W))` in `ZMod p → D`
surjectively onto `⊤ : Subgroup D`. -/
theorem map_evalZero_comap_inl_lowerCentralSeries_eq_top {D : Type*} [Group D] {p : ℕ}
    [Fact p.Prime] :
    (((⊤ : Subgroup
        (PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p))).lowerCentralSeries
          (p - 1)).comap SemidirectProduct.inl).map
      (Pi.evalMonoidHom (fun _ : ZMod p ↦ D) (0 : ZMod p)) = ⊤ := by
  rw [eq_top_iff]
  intro d _
  obtain ⟨hright, hlcs, -, heval0⟩ :=
    kaloujnineCommutator_mem_and_eval (p := p) d (le_refl (p - 1))
  have hinl : SemidirectProduct.inl (kaloujnineCommutator p (p - 1) d).left =
      kaloujnineCommutator p (p - 1) d := SemidirectProduct.ext rfl hright.symm
  exact ⟨(kaloujnineCommutator p (p - 1) d).left, hinl.symm ▸ hlcs, heval0⟩

/-- **Kaloujnine's inductive lower-central-series nonvanishing step**: if `1 ≤ c` and
`(⊤ : Subgroup D).lowerCentralSeries (c - 1) ≠ ⊥`, then for prime `p` the `(p * c - 1)`-th lower
central series term of `PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)` is
nontrivial. -/
theorem lowerCentralSeries_wreath_ne_bot {D : Type*} [Group D] {p : ℕ} [hp : Fact p.Prime]
    {c : ℕ} (hc : 1 ≤ c) (hD : (⊤ : Subgroup D).lowerCentralSeries (c - 1) ≠ ⊥) :
    (⊤ : Subgroup
      (PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p))).lowerCentralSeries
        (p * c - 1) ≠ ⊥ := by
  let W := PermutationWreathProduct D (Multiplicative (ZMod p)) (ZMod p)
  let L₀ : Subgroup (ZMod p → D) :=
    ((⊤ : Subgroup W).lowerCentralSeries (p - 1)).comap SemidirectProduct.inl
  let K : Subgroup W := L₀.map SemidirectProduct.inl
  have hL₀_ne : L₀.lowerCentralSeries (c - 1) ≠ ⊥ := fun hbot ↦ hD <| by
    have hmap := congrArg (Subgroup.map (Pi.evalMonoidHom (fun _ : ZMod p ↦ D) 0)) hbot
    rwa [Subgroup.map_lowerCentralSeries, map_evalZero_comap_inl_lowerCentralSeries_eq_top,
      Subgroup.map_bot] at hmap
  have hK_ne : K.lowerCentralSeries (c - 1) ≠ ⊥ := by
    rw [← Subgroup.map_lowerCentralSeries]
    exact fun hbot ↦ hL₀_ne
      ((Subgroup.map_eq_bot_iff_of_injective _ SemidirectProduct.inl_injective).mp hbot)
  have hK_le : K ≤ (⊤ : Subgroup W).lowerCentralSeries (p - 1) := Subgroup.map_comap_le _ _
  have hle : K.lowerCentralSeries (c - 1) ≤ (⊤ : Subgroup W).lowerCentralSeries (p * c - 1) := by
    have hscale :=
      Subgroup.lowerCentralSeries_le_of_le_lowerCentralSeries hp.out.one_le hK_le (c - 1)
    rwa [Nat.sub_add_cancel hc, mul_comm] at hscale
  exact fun hbot ↦ hK_ne (le_bot_iff.mp (hbot ▸ hle))

/-- For any prime `p` and depth `r ≥ 1`, the `(p ^ (r - 1) - 1)`-th term of the lower central
series of `iteratedCyclicWreath p r` is nontrivial. -/
theorem lowerCentralSeries_pred_iteratedCyclicWreath_ne_bot {p : ℕ} [hp : Fact p.Prime] {r : ℕ}
    (hr : 1 ≤ r) :
    (⊤ : Subgroup (iteratedCyclicWreath p r)).lowerCentralSeries (p ^ (r - 1) - 1) ≠ ⊥ := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction k with
  | zero =>
    simp only [pow_zero, Nat.sub_self, Subgroup.lowerCentralSeries_zero]
    have hnt : Nontrivial (iteratedCyclicWreath p 1) := by
      apply Fintype.one_lt_card_iff_nontrivial.mp
      rw [card_iteratedCyclicWreath_geom_sum, Finset.sum_range_one, pow_zero, pow_one]
      exact hp.out.one_lt
    exact top_ne_bot
  | succ k ih =>
    have hstep := lowerCentralSeries_wreath_ne_bot (D := iteratedCyclicWreath p (k + 1)) (p := p)
      (Nat.one_le_pow k p hp.out.pos) ih
    rw [← pow_succ' p k] at hstep
    exact hstep

/-- **Kaloujnine's Nilpotency Class Theorem (1946)** for iterated cyclic permutation wreath
products: for any prime `p` and depth `r ≥ 1`,
`Group.nilpotencyClass (iteratedCyclicWreath p r) = p ^ (r - 1)`. -/
theorem nilpotencyClass_iteratedCyclicWreath {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    Group.nilpotencyClass (iteratedCyclicWreath p r) = p ^ (r - 1) := by
  refine le_antisymm (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp
    (lowerCentralSeries_iteratedCyclicWreath_eq_bot hr)) ?_
  by_contra hlt
  have hpos : 1 ≤ p ^ (r - 1) := Nat.one_le_pow (r - 1) p hp.out.pos
  have hle_pred : Group.nilpotencyClass (iteratedCyclicWreath p r) ≤ p ^ (r - 1) - 1 := by omega
  exact lowerCentralSeries_pred_iteratedCyclicWreath_ne_bot hr
    (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hle_pred)

private lemma nilpotencyClass_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.nilpotencyClass G = Group.nilpotencyClass H := by
  by_cases hG : Group.IsNilpotent G
  · have : Group.IsNilpotent H := Group.nilpotent_of_mulEquiv e
    exact le_antisymm
      (Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective)
      (Group.nilpotencyClass_le_of_surjective e.toMonoidHom e.surjective)
  · rw [Group.nilpotencyClass_of_not_nilpotent hG,
      Group.nilpotencyClass_of_not_nilpotent (mt (Group.isNilpotent_congr e).mpr hG)]

/-- Every Sylow `p`-subgroup of `Equiv.Perm α` on a finite type `α` of prime-power cardinality
`Nat.card α = p ^ r` is isomorphic as a group to `iteratedCyclicWreath p r`. -/
theorem nonempty_mulEquiv_iteratedCyclicWreath_of_sylow_perm {α : Type*} [Finite α]
    {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hcard : Nat.card α = p ^ r)
    (P : Sylow p (Equiv.Perm α)) :
    Nonempty (P ≃* iteratedCyclicWreath p r) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have eα : α ≃ Fin (p ^ r) := Finite.equivFinOfCardEq hcard
  let φ : iteratedCyclicWreath p r →* Equiv.Perm α :=
    (Equiv.permCongrHom eα.symm).toMonoidHom.comp (iteratedCyclicWreathToPerm p r)
  have hφ : Function.Injective φ :=
    (Equiv.permCongrHom eα.symm).injective.comp (iteratedCyclicWreathToPerm_injective p r)
  have hdigits_sum : (Nat.digits p (p ^ r)).sum = 1 := by
    rw [show p ^ r = p ^ r * 1 from (mul_one _).symm,
      Nat.digits_base_pow_mul hp.out.one_lt zero_lt_one,
      Nat.digits_of_lt p 1 one_ne_zero hp.out.one_lt, List.sum_append, List.sum_replicate,
      smul_zero, zero_add, List.sum_singleton]
  have hval : padicValNat p (p ^ r).factorial = (p ^ r - 1) / (p - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp2)
    rw [sub_one_mul_padicValNat_factorial_eq p (p ^ r), hdigits_sum,
      ← geom_sum_eq_pow_sub_one_div hp2 r, sub_one_mul_geom_sum_eq hp.out.one_le r]
  have hcard_range : Nat.card φ.range = p ^ (Nat.card (Equiv.Perm α)).factorization p := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv, Nat.card_eq_fintype_card,
      (card_iteratedCyclicWreath p hp2 r).2.2, Nat.card_perm, hcard,
      Nat.factorization_def (p ^ r).factorial hp.out, ← Nat.padicValNat_def, hval]
  exact ⟨(P.equiv (Sylow.ofCard φ.range hcard_range)).trans (MonoidHom.ofInjective hφ).symm⟩

/-- For any finite type `α` with `Nat.card α = p ^ r` (`p` prime, `1 ≤ r`) and any Sylow
`p`-subgroup `P : Sylow p (Equiv.Perm α)`, the `p ^ (r - 1)`-th term of the lower central series of
`P` vanishes. -/
theorem lowerCentralSeries_sylow_perm_pow_eq_bot {α : Type*} [Finite α]
    {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) (hcard : Nat.card α = p ^ r)
    (P : Sylow p (Equiv.Perm α)) :
    (⊤ : Subgroup P).lowerCentralSeries (p ^ (r - 1)) = ⊥ := by
  obtain ⟨e⟩ := nonempty_mulEquiv_iteratedCyclicWreath_of_sylow_perm hcard P
  apply (Subgroup.map_eq_bot_iff_of_injective (f := e.toMonoidHom) _ e.injective).mp
  rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]
  exact lowerCentralSeries_iteratedCyclicWreath_eq_bot hr

/-- **Kaloujnine's Nilpotency Class Theorem for Sylow `p`-Subgroups of Symmetric Groups**: if `α`
is finite with `Nat.card α = p ^ r` (`p` prime, `1 ≤ r`), then every Sylow `p`-subgroup
`P : Sylow p (Equiv.Perm α)` has nilpotency class `p ^ (r - 1)`. -/
theorem nilpotencyClass_sylow_perm_pow {α : Type*} [Finite α]
    {p : ℕ} [Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) (hcard : Nat.card α = p ^ r)
    (P : Sylow p (Equiv.Perm α)) :
    Group.nilpotencyClass P = p ^ (r - 1) := by
  obtain ⟨e⟩ := nonempty_mulEquiv_iteratedCyclicWreath_of_sylow_perm hcard P
  rw [nilpotencyClass_congr e, nilpotencyClass_iteratedCyclicWreath hr]

end LowerBoundAndClass

/-! ### 4. Concrete Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Concrete witness at `p = 2, r = 2`: `iteratedCyclicWreath 2 2` (the dihedral group of order `8`
inside `Perm (Fin 4)`) has nilpotency class `2`. -/
theorem nilpotencyClass_iteratedCyclicWreath_two_two :
    Group.nilpotencyClass (iteratedCyclicWreath 2 2) = 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using nilpotencyClass_iteratedCyclicWreath (p := 2) (r := 2) (by decide)

/-- Concrete witness at `p = 3, r = 2`: `iteratedCyclicWreath 3 2` (the Sylow `3`-subgroup of order
`81` inside `Perm (Fin 9)`) has nilpotency class `3`. -/
theorem nilpotencyClass_iteratedCyclicWreath_three_two :
    Group.nilpotencyClass (iteratedCyclicWreath 3 2) = 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using nilpotencyClass_iteratedCyclicWreath (p := 3) (r := 2) (by decide)

/-- Sharpness witness for the hypothesis `1 ≤ r` in `nilpotencyClass_iteratedCyclicWreath`: at
depth `r = 0`, `iteratedCyclicWreath p 0` is trivial of nilpotency class `0`, whereas the truncated
exponent formula `p ^ (0 - 1)` evaluates to `1 ≠ 0`. -/
theorem nilpotencyClass_iteratedCyclicWreath_zero (p : ℕ) [NeZero p] :
    Group.nilpotencyClass (iteratedCyclicWreath p 0) = 0 := by
  have hsub : Subsingleton (iteratedCyclicWreath p 0) := by
    rw [iteratedCyclicWreath_zero]; infer_instance
  exact Group.nilpotencyClass_zero_iff_subsingleton.mpr hsub

end Witnesses

end PermutationWreathProduct

end PaperLib
