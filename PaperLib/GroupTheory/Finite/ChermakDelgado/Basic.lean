module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.SetTheory.Cardinal.NatCard

import Mathlib.GroupTheory.Index

/-!
# The Chermak–Delgado Measure, Maximizing Predicate, Carrier, and Basic Bounds

Foundational definitions and basic properties of the **Chermak–Delgado measure**
(Chermak and Delgado, 1989; Isaacs, *Finite Group Theory*, Section 1G) on a finite group $G$:

- **Measure, maximum, predicate, and carrier**:
  $m_G(H) = \lvert H \rvert \cdot \lvert C_G(H) \rvert$ (`Subgroup.chermakDelgadoMeasure`),
  $m^*(G) = \max_{H \le G} m_G(H)$ (`Group.maxChermakDelgadoMeasure`), the maximizing predicate
  `Subgroup.IsChermakDelgado`, and the bundled carrier `ChermakDelgado G` with `SetLike`,
  `PartialOrder`, `SubgroupClass`, `ChermakDelgado.toSubgroupOrderEmbedding`, `Nonempty`, and
  `Finite` instances.
- **Bounds, abelian characterization, double-centralizer monotonicity, and functoriality**:
  $m_G(H) > 0$, $m_G(\bot) = \lvert G \rvert$,
  $m_G(\top) = \lvert G \rvert \cdot \lvert Z(G) \rvert \le m^*(G) \le \lvert G \rvert^2$,
  $m_G(H) = \lvert G \rvert^2 \iff H = \top \wedge G \text{ is abelian}$,
  $m^*(G) = \lvert G \rvert^2 \iff G \text{ is abelian}$, isomorphism and conjugation invariance,
  and $m_G(H) \le m_G(C_G(H))$ with equality iff $C_G(C_G(H)) = H$.

## Main declarations

- `Subgroup.chermakDelgadoMeasure`, `Group.maxChermakDelgadoMeasure`,
  `Subgroup.IsChermakDelgado`, `ChermakDelgado`, `ChermakDelgado.toSubgroupOrderEmbedding`.
- `Subgroup.chermakDelgadoMeasure_pos`, `Group.maxChermakDelgadoMeasure_pos`,
  `Subgroup.chermakDelgadoMeasure_bot`, `Subgroup.chermakDelgadoMeasure_top`,
  `Group.natCard_mul_center_le_maxChermakDelgadoMeasure`, `Subgroup.chermakDelgadoMeasure_le_sq`,
  `Subgroup.chermakDelgadoMeasure_eq_sq_iff`, `Group.maxChermakDelgadoMeasure_eq_sq_iff`,
  `Subgroup.chermakDelgadoMeasure_map_mulEquiv`, `MulEquiv.maxChermakDelgadoMeasure_congr`,
  `Subgroup.IsChermakDelgado.map_equiv`, `Subgroup.IsChermakDelgado.conj`,
  `Subgroup.chermakDelgadoMeasure_le_centralizer`,
  `Subgroup.chermakDelgadoMeasure_centralizer_eq_iff`.

## References

* Georgiana Fasolă, Marius Tărnăuceanu, *Finite groups with large Chermak-Delgado lattices*,
  arXiv:2209.00705 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Definitions of the Chermak–Delgado Measure, Maximizing Predicate, and Carrier -/

namespace Subgroup

section MeasureDef

variable {G : Type*} [Group G]

/-- The **Chermak–Delgado measure** $m_G(H) = \lvert H \rvert \cdot \lvert C_G(H) \rvert$ of a
subgroup $H \le G$, valued in `ℕ` via `Nat.card`. -/
noncomputable def chermakDelgadoMeasure (H : Subgroup G) : ℕ :=
  Nat.card H * Nat.card ↥(centralizer (H : Set G))

/-- Definitional expansion of `Subgroup.chermakDelgadoMeasure`. -/
theorem chermakDelgadoMeasure_def (H : Subgroup G) :
    H.chermakDelgadoMeasure = Nat.card H * Nat.card ↥(centralizer (H : Set G)) := rfl

/-- The Chermak–Delgado measure of $\bot \le G$ equals $\lvert G \rvert$. -/
@[simp, grind =]
theorem chermakDelgadoMeasure_bot : (⊥ : Subgroup G).chermakDelgadoMeasure = Nat.card G := by
  have hcent : centralizer ((⊥ : Subgroup G) : Set G) = ⊤ := by
    rw [centralizer_eq_top_iff_subset, coe_bot]
    exact Set.singleton_subset_iff.mpr (Subgroup.one_mem (center G))
  rw [chermakDelgadoMeasure_def, hcent, Subgroup.card_bot, one_mul, Subgroup.card_top]

/-- The Chermak–Delgado measure of $\top \le G$ equals
$\lvert G \rvert \cdot \lvert Z(G) \rvert$. -/
@[simp, grind =]
theorem chermakDelgadoMeasure_top :
    (⊤ : Subgroup G).chermakDelgadoMeasure = Nat.card G * Nat.card ↥(center G) := by
  rw [chermakDelgadoMeasure_def, coe_top, centralizer_univ, Subgroup.card_top]

end MeasureDef

end Subgroup

namespace Group

section MaxMeasure

variable (G : Type*) [Group G] [Finite G]

/-- The **maximum Chermak–Delgado measure** $m^*(G) = \max_{H \le G} m_G(H)$ of a finite group
$G$. -/
noncomputable def maxChermakDelgadoMeasure : ℕ := by
  classical exact (Fintype.ofFinite (Subgroup G)).elems.sup Subgroup.chermakDelgadoMeasure

/-- Definitional expansion of `Group.maxChermakDelgadoMeasure`. -/
theorem maxChermakDelgadoMeasure_def :
    maxChermakDelgadoMeasure G =
      by classical exact (Fintype.ofFinite (Subgroup G)).elems.sup Subgroup.chermakDelgadoMeasure :=
  rfl

variable {G} in
/-- Every subgroup $H \le G$ of a finite group satisfies $m_G(H) \le m^*(G)$. -/
theorem chermakDelgadoMeasure_le_max (H : Subgroup G) :
    H.chermakDelgadoMeasure ≤ maxChermakDelgadoMeasure G := by
  rw [maxChermakDelgadoMeasure_def]
  classical
  exact Finset.le_sup (f := Subgroup.chermakDelgadoMeasure)
    ((Fintype.ofFinite (Subgroup G)).complete H)

/-- Every finite group $G$ possesses at least one subgroup attaining $m^*(G)$. -/
theorem exists_chermakDelgadoMeasure_eq_max :
    ∃ H : Subgroup G, H.chermakDelgadoMeasure = maxChermakDelgadoMeasure G := by
  rw [maxChermakDelgadoMeasure_def]
  classical
  let inst := Fintype.ofFinite (Subgroup G)
  obtain ⟨H, _, hH⟩ := Finset.exists_mem_eq_sup inst.elems ⟨⊥, inst.complete ⊥⟩
    Subgroup.chermakDelgadoMeasure
  exact ⟨H, hH.symm⟩

end MaxMeasure

end Group

namespace Subgroup

section IsChermakDelgadoDef

variable {G : Type*} [Group G] [Finite G]

/-- A subgroup $H \le G$ of a finite group is a **Chermak–Delgado subgroup** (`H.IsChermakDelgado`)
if $m_G(H) = m^*(G)$. -/
def IsChermakDelgado (H : Subgroup G) : Prop :=
  H.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G

/-- Definitional expansion of `Subgroup.IsChermakDelgado`. -/
theorem isChermakDelgado_def (H : Subgroup G) :
    H.IsChermakDelgado = (H.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G) := rfl

/-- Characterization of `Subgroup.IsChermakDelgado` by equality with $m^*(G)$. -/
@[simp, grind =]
theorem isChermakDelgado_iff {H : Subgroup G} :
    H.IsChermakDelgado ↔ H.chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G := Iff.rfl

/-- Characterization of Chermak–Delgado subgroups by pairwise measure dominance. -/
theorem isChermakDelgado_iff_forall_le {H : Subgroup G} :
    H.IsChermakDelgado ↔ ∀ K : Subgroup G, K.chermakDelgadoMeasure ≤ H.chermakDelgadoMeasure := by
  rw [isChermakDelgado_iff]
  refine ⟨fun hH K ↦ hH ▸ Group.chermakDelgadoMeasure_le_max K, fun hle ↦ ?_⟩
  obtain ⟨M, hM⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
  exact le_antisymm (Group.chermakDelgadoMeasure_le_max H) (hM ▸ hle M)

end IsChermakDelgadoDef

end Subgroup

/-- Bundled carrier of **Chermak–Delgado subgroups** $\mathcal{CD}(G)$ of a finite group $G$. -/
@[ext]
structure ChermakDelgado (G : Type*) [Group G] [Finite G] where
  /-- The underlying subgroup of $G$. -/
  toSubgroup : Subgroup G
  /-- Proof that the underlying subgroup maximizes the Chermak–Delgado measure on $G$. -/
  isChermakDelgado' : toSubgroup.IsChermakDelgado

namespace ChermakDelgado

section CarrierAPI

variable {G : Type*} [Group G] [Finite G]

/-- The forgetful projection from `ChermakDelgado G` to `Subgroup G` is injective. -/
theorem toSubgroup_injective :
    Function.Injective (toSubgroup : ChermakDelgado G → Subgroup G) := by
  rintro ⟨H₁, _⟩ ⟨H₂, _⟩ h; cases h; rfl

/-- Two Chermak–Delgado subgroups are equal if and only if their underlying subgroups are equal. -/
@[simp, grind =]
theorem toSubgroup_inj {H K : ChermakDelgado G} : H.toSubgroup = K.toSubgroup ↔ H = K :=
  toSubgroup_injective.eq_iff

/-- Every `H : ChermakDelgado G` satisfies `Subgroup.IsChermakDelgado`. -/
theorem isChermakDelgado (H : ChermakDelgado G) : H.toSubgroup.IsChermakDelgado :=
  H.isChermakDelgado'

/-- Underlying-set membership on `ChermakDelgado G`. -/
instance instSetLike : SetLike (ChermakDelgado G) G where
  coe H := H.toSubgroup
  coe_injective _ _ h := toSubgroup_injective (SetLike.coe_injective h)

/-- Inclusion partial order on `ChermakDelgado G`. -/
instance instPartialOrder : PartialOrder (ChermakDelgado G) :=
  PartialOrder.ofSetLike (ChermakDelgado G)

/-- `ChermakDelgado G` forms a `SubgroupClass` of $G$. -/
instance instSubgroupClass : SubgroupClass (ChermakDelgado G) G where
  mul_mem {H} := H.toSubgroup.mul_mem
  one_mem H := H.toSubgroup.one_mem
  inv_mem {H} := H.toSubgroup.inv_mem

/-- Coercion from `ChermakDelgado G` to `Subgroup G`. -/
instance instCoeOutSubgroup : CoeOut (ChermakDelgado G) (Subgroup G) where coe := toSubgroup

/-- Membership in `H.toSubgroup` agrees with membership in `H`. -/
@[simp, grind =]
theorem mem_toSubgroup {H : ChermakDelgado G} {x : G} : x ∈ H.toSubgroup ↔ x ∈ H := Iff.rfl

/-- Coercion of `H.toSubgroup` to `Set G` agrees with the coercion of `H`. -/
@[simp]
theorem coe_toSubgroup (H : ChermakDelgado G) : (H.toSubgroup : Set G) = (H : Set G) := rfl

/-- Order comparison on `ChermakDelgado G` is inherited from `Subgroup G`. -/
@[simp, grind =]
theorem toSubgroup_le {H K : ChermakDelgado G} : H.toSubgroup ≤ K.toSubgroup ↔ H ≤ K := Iff.rfl

/-- Strict order comparison on `ChermakDelgado G` is inherited from `Subgroup G`. -/
@[simp, grind =]
theorem toSubgroup_lt {H K : ChermakDelgado G} : H.toSubgroup < K.toSubgroup ↔ H < K := Iff.rfl

/-- Canonical order embedding from `ChermakDelgado G` into `Subgroup G`. -/
def toSubgroupOrderEmbedding : ChermakDelgado G ↪o Subgroup G where
  toFun := toSubgroup
  inj' := toSubgroup_injective
  map_rel_iff' := Iff.rfl

/-- Definitional expansion of `ChermakDelgado.toSubgroupOrderEmbedding`. -/
theorem toSubgroupOrderEmbedding_def :
    (toSubgroupOrderEmbedding : ChermakDelgado G ↪o Subgroup G) =
      ⟨⟨toSubgroup, toSubgroup_injective⟩, Iff.rfl⟩ := rfl

/-- Evaluation of `ChermakDelgado.toSubgroupOrderEmbedding` returns the underlying subgroup. -/
@[simp, grind =]
theorem toSubgroupOrderEmbedding_apply (H : ChermakDelgado G) :
    toSubgroupOrderEmbedding H = H.toSubgroup := rfl

/-- `ChermakDelgado G` is nonempty for every finite group $G$. -/
instance instNonempty : Nonempty (ChermakDelgado G) :=
  let ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max G; ⟨⟨H, hH⟩⟩

/-- `ChermakDelgado G` is finite for every finite group $G$. -/
instance instFinite : Finite (ChermakDelgado G) :=
  Finite.of_injective toSubgroup toSubgroup_injective

end CarrierAPI

end ChermakDelgado

/-! ### 2. Positivity, Bounds, Abelian Characterization, and Functoriality -/

private lemma natCard_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H < ⊤) : Nat.card H < Nat.card G := by
  have hidx0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx1 : H.index ≠ 1 := fun h1 ↦ hH.ne (Subgroup.index_eq_one.mp h1)
  calc Nat.card H = Nat.card H * 1 := (mul_one _).symm
    _ < Nat.card H * H.index := Nat.mul_lt_mul_of_pos_left (by omega) Nat.card_pos
    _ = Nat.card G := H.card_mul_index

private lemma natCard_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hHK : H < K) : Nat.card H < Nat.card K := by
  have hsub_lt : H.subgroupOf K < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ hHK.ne (le_antisymm hHK.le fun k hk ↦ ?_)
    have hmem : (⟨k, hk⟩ : K) ∈ H.subgroupOf K := htop ▸ Subgroup.mem_top _
    exact hmem
  simpa only [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK.le).toEquiv] using
    natCard_lt_of_lt_top hsub_lt

private lemma eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K :=
  (lt_or_eq_of_le hle).resolve_left fun hlt ↦ (natCard_lt_of_lt hlt).ne hcard

namespace Subgroup

section BoundsAndInvariance

variable {G G' : Type*} [Group G] [Group G']

section FiniteBounds

variable [Finite G]

/-- For every subgroup $H$ of a finite group $G$, $m_G(H) > 0$. -/
theorem chermakDelgadoMeasure_pos (H : Subgroup G) : 0 < H.chermakDelgadoMeasure :=
  Nat.mul_pos Nat.card_pos Nat.card_pos

/-- Every subgroup $H \le G$ of a finite group satisfies $m_G(H) \le \lvert G \rvert^2$. -/
theorem chermakDelgadoMeasure_le_sq (H : Subgroup G) :
    H.chermakDelgadoMeasure ≤ Nat.card G ^ 2 := by
  rw [chermakDelgadoMeasure_def, sq]
  exact Nat.mul_le_mul (Nat.card_le_card_of_injective H.subtype Subtype.val_injective)
    (Nat.card_le_card_of_injective (centralizer (H : Set G)).subtype Subtype.val_injective)

/-- In a finite group $G$, $m_G(H) = \lvert G \rvert^2 \iff H = \top \wedge
\mathrm{IsMulCommutative}\;G$. -/
theorem chermakDelgadoMeasure_eq_sq_iff {H : Subgroup G} :
    H.chermakDelgadoMeasure = Nat.card G ^ 2 ↔ H = ⊤ ∧ IsMulCommutative G := by
  refine ⟨fun hsq ↦ ?_, fun ⟨hH, _⟩ ↦ by subst hH; rw [chermakDelgadoMeasure_top, center_eq_top,
    Subgroup.card_top, sq]⟩
  have hH_le := Nat.card_le_card_of_injective H.subtype Subtype.val_injective
  have hC_le :=
    Nat.card_le_card_of_injective (centralizer (H : Set G)).subtype Subtype.val_injective
  have hH_eq : Nat.card H = Nat.card G := by
    by_contra hne
    have hprod : Nat.card H * Nat.card ↥(centralizer (H : Set G)) < Nat.card G ^ 2 := by
      rw [sq]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hC_le)
        (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hH_le hne) Nat.card_pos)
    exact hprod.ne (chermakDelgadoMeasure_def H ▸ hsq)
  have hH_top : H = ⊤ := eq_of_le_of_natCard_eq le_top (hH_eq.trans Subgroup.card_top.symm)
  subst hH_top
  rw [chermakDelgadoMeasure_top, sq] at hsq
  exact ⟨rfl, center_eq_top_iff.mp (eq_of_le_of_natCard_eq le_top
    ((Nat.eq_of_mul_eq_mul_left Nat.card_pos hsq).trans Subgroup.card_top.symm))⟩

/-- Double-centralizer monotonicity: $m_G(H) \le m_G(C_G(H))$ for any subgroup $H \le G$. -/
theorem chermakDelgadoMeasure_le_centralizer (H : Subgroup G) :
    H.chermakDelgadoMeasure ≤ (centralizer (H : Set G)).chermakDelgadoMeasure := by
  rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def, mul_comm (Nat.card H)]
  have hle : H ≤ centralizer (centralizer (H : Set G) : Set G) :=
    Set.subset_centralizer_centralizer
  exact Nat.mul_le_mul_left _
    (Nat.card_le_card_of_injective (inclusion hle) (inclusion_injective hle))

/-- Equality $m_G(C_G(H)) = m_G(H)$ holds if and only if $C_G(C_G(H)) = H$. -/
theorem chermakDelgadoMeasure_centralizer_eq_iff (H : Subgroup G) :
    (centralizer (H : Set G)).chermakDelgadoMeasure = H.chermakDelgadoMeasure ↔
      centralizer (centralizer (H : Set G) : Set G) = H := by
  have hle : H ≤ centralizer (centralizer (H : Set G) : Set G) :=
    Set.subset_centralizer_centralizer
  refine ⟨fun heq ↦ ?_, fun hcc ↦ ?_⟩
  · rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def,
      mul_comm (Nat.card ↥(centralizer (H : Set G)))] at heq
    exact (eq_of_le_of_natCard_eq hle (Nat.eq_of_mul_eq_mul_right Nat.card_pos heq).symm).symm
  · rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def, hcc, mul_comm]

end FiniteBounds

/-- Group isomorphisms commute with subgroup centralizers: $e(C_G(H)) = C_{G'}(e(H))$. -/
theorem map_centralizer_mulEquiv (e : G ≃* G') (H : Subgroup G) :
    (centralizer (H : Set G)).map (e : G →* G') =
      centralizer ((H.map (e : G →* G') : Subgroup G') : Set G') := by
  refine le_antisymm (by rw [coe_map]; exact map_centralizer_le_centralizer_image _ _) fun y hy ↦ ?_
  refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
  rw [SetLike.mem_coe, mem_centralizer_iff]
  exact fun x hx ↦ e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact mem_centralizer_iff.mp hy (e x) (mem_map_of_mem (e : G →* G') hx))

/-- Group isomorphisms preserve the Chermak–Delgado measure of every subgroup. -/
@[simp, grind =]
theorem chermakDelgadoMeasure_map_mulEquiv (e : G ≃* G') (H : Subgroup G) :
    (H.map (e : G →* G')).chermakDelgadoMeasure = H.chermakDelgadoMeasure := by
  rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def, ← map_centralizer_mulEquiv e H]
  exact congrArg₂ (· * ·) (Nat.card_congr (e.subgroupMap H).symm.toEquiv)
    (Nat.card_congr (e.subgroupMap (centralizer (H : Set G))).symm.toEquiv)

/-- Group isomorphisms (via `MulEquiv.toMonoidHom`) preserve the Chermak–Delgado measure. -/
theorem chermakDelgadoMeasure_map_toMonoidHom (e : G ≃* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).chermakDelgadoMeasure = H.chermakDelgadoMeasure :=
  chermakDelgadoMeasure_map_mulEquiv e H

/-- Inner automorphisms preserve the Chermak–Delgado measure: $m_G(g H g^{-1}) = m_G(H)$. -/
@[simp, grind =]
theorem chermakDelgadoMeasure_conj (g : G) (H : Subgroup G) :
    (MulAut.conj g • H : Subgroup G).chermakDelgadoMeasure = H.chermakDelgadoMeasure :=
  chermakDelgadoMeasure_map_mulEquiv (MulAut.conj g) H

end BoundsAndInvariance

end Subgroup

namespace Group

section MaxBounds

variable (G : Type*) [Group G] [Finite G]

/-- The maximum Chermak–Delgado measure of a finite group is strictly positive. -/
theorem maxChermakDelgadoMeasure_pos : 0 < maxChermakDelgadoMeasure G :=
  lt_of_lt_of_le (Subgroup.chermakDelgadoMeasure_pos ⊥) (chermakDelgadoMeasure_le_max ⊥)

/-- Lower bound on $m^*(G)$ from $\bot$: $\lvert G \rvert \le m^*(G)$. -/
theorem natCard_le_maxChermakDelgadoMeasure : Nat.card G ≤ maxChermakDelgadoMeasure G := by
  simpa only [Subgroup.chermakDelgadoMeasure_bot] using
    chermakDelgadoMeasure_le_max (⊥ : Subgroup G)

/-- Lower bound on $m^*(G)$ from $\top$: $\lvert G \rvert \cdot \lvert Z(G) \rvert \le m^*(G)$. -/
theorem natCard_mul_center_le_maxChermakDelgadoMeasure :
    Nat.card G * Nat.card ↥(Subgroup.center G) ≤ maxChermakDelgadoMeasure G := by
  simpa only [Subgroup.chermakDelgadoMeasure_top] using
    chermakDelgadoMeasure_le_max (⊤ : Subgroup G)

/-- Upper bound on $m^*(G)$: $m^*(G) \le \lvert G \rvert^2$. -/
theorem maxChermakDelgadoMeasure_le_sq : maxChermakDelgadoMeasure G ≤ Nat.card G ^ 2 := by
  obtain ⟨H, hH⟩ := exists_chermakDelgadoMeasure_eq_max G
  exact hH ▸ H.chermakDelgadoMeasure_le_sq

/-- A finite group $G$ satisfies $m^*(G) = \lvert G \rvert^2$ iff $G$ is abelian. -/
theorem maxChermakDelgadoMeasure_eq_sq_iff :
    maxChermakDelgadoMeasure G = Nat.card G ^ 2 ↔ IsMulCommutative G := by
  refine ⟨fun hsq ↦ ?_, fun hcomm ↦ le_antisymm (maxChermakDelgadoMeasure_le_sq G) ?_⟩
  · obtain ⟨H, hH⟩ := exists_chermakDelgadoMeasure_eq_max G
    exact (Subgroup.chermakDelgadoMeasure_eq_sq_iff.mp (hH.trans hsq)).2
  · exact (Subgroup.chermakDelgadoMeasure_eq_sq_iff.mpr ⟨rfl, hcomm⟩) ▸
      chermakDelgadoMeasure_le_max ⊤

end MaxBounds

end Group

namespace MulEquiv

/-- Isomorphic finite groups have equal maximum Chermak–Delgado measures. -/
theorem maxChermakDelgadoMeasure_congr {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']
    (e : G ≃* G') :
    Group.maxChermakDelgadoMeasure G = Group.maxChermakDelgadoMeasure G' := by
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max G
    rw [← hH, ← Subgroup.chermakDelgadoMeasure_map_toMonoidHom e H]
    exact Group.chermakDelgadoMeasure_le_max (H.map e.toMonoidHom)
  · obtain ⟨H', hH'⟩ := Group.exists_chermakDelgadoMeasure_eq_max G'
    rw [← hH', ← Subgroup.chermakDelgadoMeasure_map_toMonoidHom e.symm H']
    exact Group.chermakDelgadoMeasure_le_max (H'.map e.symm.toMonoidHom)

end MulEquiv

namespace Subgroup

section IsChermakDelgadoInvariance

variable {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']

/-- Group isomorphisms map Chermak–Delgado subgroups to Chermak–Delgado subgroups. -/
theorem IsChermakDelgado.map_equiv {H : Subgroup G} (hH : H.IsChermakDelgado) (e : G ≃* G') :
    (H.map e.toMonoidHom).IsChermakDelgado := by
  rw [isChermakDelgado_iff, chermakDelgadoMeasure_map_toMonoidHom,
    ← e.maxChermakDelgadoMeasure_congr]
  exact hH

/-- Group isomorphisms preserve the `IsChermakDelgado` predicate. -/
@[grind =]
theorem isChermakDelgado_map_equiv_iff (e : G ≃* G') (H : Subgroup G) :
    (H.map (e : G →* G')).IsChermakDelgado ↔ H.IsChermakDelgado := by
  rw [isChermakDelgado_iff, isChermakDelgado_iff, chermakDelgadoMeasure_map_mulEquiv,
    e.maxChermakDelgadoMeasure_congr]

/-- Conjugates of Chermak–Delgado subgroups are Chermak–Delgado subgroups. -/
theorem IsChermakDelgado.conj {H : Subgroup G} (hH : H.IsChermakDelgado) (g : G) :
    (MulAut.conj g • H : Subgroup G).IsChermakDelgado :=
  hH.map_equiv (MulAut.conj g)

/-- Conjugation in $G$ preserves the `IsChermakDelgado` predicate. -/
@[grind =]
theorem isChermakDelgado_conj_iff (g : G) (H : Subgroup G) :
    (MulAut.conj g • H : Subgroup G).IsChermakDelgado ↔ H.IsChermakDelgado :=
  isChermakDelgado_map_equiv_iff (MulAut.conj g) H

end IsChermakDelgadoInvariance

end Subgroup
