/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Order.ModularLattice
public import PaperLib.GroupTheory.Finite.ChermakDelgado.Basic

import PaperLib.GroupTheory.Finite.ChermakDelgado.Subnormality
import TauCeti.Algebra.Group.Subgroup.ModularLaw
import TauCeti.GroupTheory.GroupExtension.Of.Surjective

/-!
# Pseudocentralizers, Pseudo Chermak–Delgado Measures, and Extension Lattices

Theory of **pseudocentralizers** relative to a homomorphism $q : G \to K$, the **pseudo
Chermak–Delgado measure** $m_G^q(H)$ on finite groups, the self-dual modular **pseudo
Chermak–Delgado lattice** $\mathcal{PCD}_q(G)$, and lift correspondence along surjective
homomorphisms and group extensions, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Subgroup.pseudocentralizer`: pseudocentralizer $C_G^q(S) = q^{-1}(C_K(q(S)))$.
- `Subgroup.pseudoChermakDelgadoMeasure`: pseudo Chermak–Delgado measure
  $m_G^q(H) = \lvert H \rvert \cdot \lvert C_G^q(H) \rvert$.
- `Group.maxPseudoChermakDelgadoMeasure`: maximum measure $m^{*,q}(G)$ on a finite group $G$.
- `Subgroup.IsPseudoChermakDelgado`, `PseudoChermakDelgado`: maximizing predicate and bundled
  lattice carrier $\mathcal{PCD}_q(G)$.
- `PseudoChermakDelgado.pseudocentralizer`, `PseudoChermakDelgado.pseudocentralizerOrderIso`:
  involutive anti-isomorphism $H \mapsto C_G^q(H)$ on $\mathcal{PCD}_q(G)$.
- `PseudoChermakDelgado.comapOrderIso`: canonical order isomorphism
  $\mathcal{CD}(K) \simeq_o \mathcal{PCD}_q(G)$ along a surjective homomorphism $q : G \to K$.

## Main results

- `Subgroup.pseudocentralizer_normal_of_normal`, `Subgroup.centralizer_le_pseudocentralizer`,
  `Subgroup.map_pseudocentralizer_eq_centralizer_map`, `Subgroup.ker_le_pseudocentralizer`,
  `Subgroup.pseudocentralizer_sup_eq_coe_mul`: structural and lattice laws ($P$-properties) for
  pseudocentralizers.
- `GroupExtension.natCard_subgroup_eq_mul`, `GroupExtension.natCard_pseudocentralizer`:
  cardinality decomposition formulas in arbitrary group extensions $1 \to G_1 \to G \to G_2 \to 1$.
- `Subgroup.pseudoChermakDelgadoMeasure_le_pseudocentralizer`,
  `Subgroup.pseudoChermakDelgadoMeasure_mul_le`, `PseudoChermakDelgado.instLattice`,
  `PseudoChermakDelgado.instBoundedOrder`, `PseudoChermakDelgado.instIsModularLattice`:
  supermodularity and self-dual bounded modular lattice structure of $\mathcal{PCD}_q(G)$.
- `GroupExtension.pseudoChermakDelgadoMeasure_eq`,
  `GroupExtension.isPseudoChermakDelgado_iff_map_and_ker_le`,
  `GroupExtension.isPseudoChermakDelgado_iff_exists_comap`: extension formulas and lift
  characterizations.
- `Group.maxPseudoChermakDelgadoMeasure_perm_fin_three_sign`,
  `Subgroup.isPseudoChermakDelgado_top_and_not_isChermakDelgado_perm_fin_three_sign`: separation
  witness on $\mathrm{Sym}(\mathrm{Fin}\, 3)$ via `Equiv.Perm.sign`.

## References

- A. Chermak and A. Delgado, *A measuring argument for finite groups*, Proc. Amer. Math. Soc.
  **107** (1989), no. 4, 907–914, `doi:10.1090/s0002-9939-1989-0994774-4`.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, American
  Mathematical Society, Providence, RI, 2008, `doi:10.1090/gsm/092`.
- R. Schmidt, *Subgroup Lattices of Groups*, De Gruyter Expositions in Mathematics **14**, Walter
  de Gruyter, Berlin, 1994, `doi:10.1515/9783110868647`.
* David Allen, José J. La Luz, Stephen Majewicz, Marcos Zyman, *Pseudocentralizers and the
  Chermak Delgado Measure of the Mod $p^{n}$ Heisenberg Group*, arXiv:2405.07080 (2024) (source
  licensed under CC BY 4.0).

## Tags

pseudocentralizer, Chermak-Delgado measure, modular lattice, group extension
-/

public section

open scoped Pointwise commutatorElement

private lemma eq_of_le_of_natCard_eq {G : Type*} [Group G] {H K : Subgroup G} [Finite K]
    (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K := by
  have hsurj : Function.Surjective (Subgroup.inclusion hle) :=
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨Subgroup.inclusion_injective hle, hcard⟩).2
  refine le_antisymm hle fun k hk ↦ ?_
  obtain ⟨⟨x, hx⟩, hval⟩ := hsurj ⟨k, hk⟩
  have hxk : x = k := congrArg Subtype.val hval
  exact hxk ▸ hx

private lemma mul_comm_set_of_coe_mul_eq_sup {G : Type*} [Group G] {A B : Subgroup G}
    (hsup : (A : Set G) * (B : Set G) = ((A ⊔ B : Subgroup G) : Set G)) :
    (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G) := by
  calc (A : Set G) * (B : Set G) = ((A ⊔ B : Subgroup G) : Set G)⁻¹ := by rw [hsup, inv_coe_set]
    _ = (B : Set G) * (A : Set G) := by rw [← hsup, mul_inv_rev, inv_coe_set, inv_coe_set]

/-! ### 1. Pseudocentralizers and Their Structural Properties -/

namespace Subgroup

section Pseudocentralizer

variable {G K : Type*} [Group G] [Group K] (q : G →* K) (S : Set G)

/-- The **pseudocentralizer** $C_G^q(S) = q^{-1}(C_K(q(S)))$ of $S \subseteq G$ relative to
$q : G \to K$. -/
@[expose] def pseudocentralizer (q : G →* K) (S : Set G) : Subgroup G :=
  (centralizer (q '' S)).comap q

/-- Definitional expansion of `Subgroup.pseudocentralizer`. -/
theorem pseudocentralizer_def : pseudocentralizer q S = (centralizer (q '' S)).comap q := rfl

/-- Membership characterization for `Subgroup.pseudocentralizer q S`. -/
@[simp, grind =]
theorem mem_pseudocentralizer_iff {g : G} :
    g ∈ pseudocentralizer q S ↔ ∀ s ∈ S, q s * q g = q g * q s := by
  simp only [pseudocentralizer, mem_comap, mem_centralizer_iff, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Membership in `Subgroup.pseudocentralizer q S` via $s^{-1} g^{-1} s g \in \ker(q)$. -/
theorem mem_pseudocentralizer_iff_commutator_mem_ker {g : G} :
    g ∈ pseudocentralizer q S ↔ ∀ s ∈ S, s⁻¹ * g⁻¹ * s * g ∈ q.ker := by
  rw [mem_pseudocentralizer_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc (q s)⁻¹,
    mul_assoc (q s)⁻¹, inv_mul_eq_one, eq_comm, mul_assoc, ← eq_inv_mul_iff_mul_eq, eq_comm]

/-- Membership in `Subgroup.pseudocentralizer q S` via $\lbrack s, g \rbrack \in \ker(q)$. -/
theorem mem_pseudocentralizer_iff_commutatorElement_mem_ker {g : G} :
    g ∈ pseudocentralizer q S ↔ ∀ s ∈ S, ⁅s, g⁆ ∈ q.ker := by
  rw [mem_pseudocentralizer_iff]
  refine forall₂_congr fun s _ ↦ ?_
  rw [commutatorElement_def, MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_inv_eq_iff_eq_mul, one_mul, mul_inv_eq_iff_eq_mul]

/-- The pseudocentralizer of a normal subgroup $H \trianglelefteq G$ is normal in $G$. -/
theorem pseudocentralizer_normal_of_normal (H : Subgroup G) [hH : H.Normal] :
    (pseudocentralizer q (H : Set G)).Normal := by
  refine ⟨fun g hg x ↦ (mem_pseudocentralizer_iff q (H : Set G)).mpr fun h hh ↦ ?_⟩
  have hconj : x⁻¹ * h * x ∈ H := by simpa [mul_assoc] using hH.conj_mem h hh x⁻¹
  have hcomm := (mem_pseudocentralizer_iff q (H : Set G)).mp hg (x⁻¹ * h * x) hconj
  simp only [map_mul, map_inv] at hcomm ⊢
  calc q h * (q x * q g * (q x)⁻¹)
      = q x * ((q x)⁻¹ * q h * q x * q g) * (q x)⁻¹ := by group
    _ = q x * (q g * ((q x)⁻¹ * q h * q x)) * (q x)⁻¹ := by rw [hcomm]
    _ = q x * q g * (q x)⁻¹ * q h := by group

/-- The pseudocentralizer relative to `MonoidHom.id G` coincides with `Subgroup.centralizer`. -/
@[simp]
theorem pseudocentralizer_id : pseudocentralizer (MonoidHom.id G) S = centralizer S := by
  ext g; simp [mem_centralizer_iff]

/-- The pseudocentralizer relative to any homomorphism into a commutative group is $\top$. -/
@[simp]
theorem pseudocentralizer_eq_top_of_isMulCommutative [IsMulCommutative K] :
    pseudocentralizer q S = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ (mem_pseudocentralizer_iff q S).mpr fun _ _ ↦ mul_comm' _ _

/-- The pseudocentralizer relative to any homomorphism into a subsingleton group is $\top$. -/
theorem pseudocentralizer_trivial [Subsingleton K] : pseudocentralizer q S = ⊤ :=
  pseudocentralizer_eq_top_of_isMulCommutative q S

/-- The pseudocentralizer of the trivial subgroup $\bot$ is $\top$. -/
theorem pseudocentralizer_bot : pseudocentralizer q ((⊥ : Subgroup G) : Set G) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ (mem_pseudocentralizer_iff q _).mpr fun s hs ↦ by
    rw [SetLike.mem_coe, mem_bot] at hs; subst hs; simp

/-- **(P1)** $C_G(S) \le C_G^q(S)$. -/
theorem centralizer_le_pseudocentralizer : centralizer S ≤ pseudocentralizer q S :=
  fun _ hg ↦ (mem_pseudocentralizer_iff q S).mpr fun s hs ↦ by
    rw [← map_mul, ← map_mul, mem_centralizer_iff.mp hg s hs]

/-- **(P2, set form)** For surjective $q : G \to K$, $q(C_G^q(S)) = C_K(q(S))$. -/
theorem map_pseudocentralizer_eq_centralizer_image (hq : Function.Surjective q) :
    (pseudocentralizer q S).map q = centralizer (q '' S) :=
  map_comap_eq_self_of_surjective hq _

/-- **(P2)** For surjective $q : G \to K$ and $H \le G$, $q(C_G^q(H)) = C_K(q(H))$. -/
theorem map_pseudocentralizer_eq_centralizer_map (hq : Function.Surjective q) (H : Subgroup G) :
    (pseudocentralizer q (H : Set G)).map q = centralizer (H.map q : Set K) := by
  rw [map_pseudocentralizer_eq_centralizer_image q (H : Set G) hq, coe_map]

/-- **(P3)** $\ker(q) \le C_G^q(S)$. -/
theorem ker_le_pseudocentralizer : q.ker ≤ pseudocentralizer q S :=
  fun _ hg ↦ (mem_pseudocentralizer_iff q S).mpr fun _ _ ↦ by
    rw [MonoidHom.mem_ker.mp hg, mul_one, one_mul]

/-- **(P5)** $C_G^q(S) = \bigsqcap_{s \in S} C_G^q(\{s\})$. -/
theorem pseudocentralizer_eq_iInf :
    pseudocentralizer q S = ⨅ s ∈ S, pseudocentralizer q {s} := by
  ext g; simp only [mem_pseudocentralizer_iff, mem_iInf, Set.mem_singleton_iff, forall_eq]

/-- **(P10)** Antitone monotonicity: $S_1 \subseteq S_2 \implies C_G^q(S_2) \le C_G^q(S_1)$. -/
theorem pseudocentralizer_antitone {S₁ S₂ : Set G} (h : S₁ ⊆ S₂) :
    pseudocentralizer q S₂ ≤ pseudocentralizer q S₁ :=
  comap_mono (centralizer_le (Set.image_mono h))

/-- **(P9)** Closure invariance: $C_G^q(\langle S \rangle) = C_G^q(S)$. -/
theorem pseudocentralizer_closure :
    pseudocentralizer q (closure S : Subgroup G) = pseudocentralizer q S := by
  have himg : q '' (closure S : Set G) = ((closure (q '' S) : Subgroup K) : Set K) := by
    rw [← coe_map, MonoidHom.map_closure]
  rw [pseudocentralizer_def, pseudocentralizer_def, himg, centralizer_closure]

/-- **(P6)** $C_G^q(H L) = C_G^q(H) \sqcap C_G^q(L)$. -/
theorem pseudocentralizer_coe_mul (H L : Subgroup G) :
    pseudocentralizer q ((H : Set G) * (L : Set G)) =
      pseudocentralizer q (H : Set G) ⊓ pseudocentralizer q (L : Set G) := by
  refine le_antisymm (le_inf
    (pseudocentralizer_antitone q fun h hh ↦ ⟨h, hh, 1, L.one_mem, mul_one h⟩)
    (pseudocentralizer_antitone q fun l hl ↦ ⟨1, H.one_mem, l, hl, one_mul l⟩)) ?_
  rintro _ ⟨hgH, hgL⟩
  refine (mem_pseudocentralizer_iff q _).mpr ?_
  rintro _ ⟨h, hh, l, hl, rfl⟩
  have h1 := (mem_pseudocentralizer_iff q _).mp hgH h hh
  have h2 := (mem_pseudocentralizer_iff q _).mp hgL l hl
  rw [map_mul, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]

/-- **(P7)** $C_G^q(H \sqcup L) = C_G^q(H L)$. -/
theorem pseudocentralizer_sup_eq_coe_mul (H L : Subgroup G) :
    pseudocentralizer q ((H ⊔ L : Subgroup G) : Set G) =
      pseudocentralizer q ((H : Set G) * (L : Set G)) := by
  rw [sup_eq_closure_mul, pseudocentralizer_closure]

/-- $C_G^q(H \sqcup L) = C_G^q(H) \sqcap C_G^q(L)$. -/
theorem pseudocentralizer_sup (H L : Subgroup G) :
    pseudocentralizer q ((H ⊔ L : Subgroup G) : Set G) =
      pseudocentralizer q (H : Set G) ⊓ pseudocentralizer q (L : Set G) := by
  rw [pseudocentralizer_sup_eq_coe_mul, pseudocentralizer_coe_mul]

/-- **(P8, lattice form)** $C_G^q(H) \sqcup C_G^q(L) \le C_G^q(H \sqcap L)$. -/
theorem sup_pseudocentralizer_le_pseudocentralizer_inf (H L : Subgroup G) :
    pseudocentralizer q (H : Set G) ⊔ pseudocentralizer q (L : Set G) ≤
      pseudocentralizer q ((H ⊓ L : Subgroup G) : Set G) :=
  sup_le (pseudocentralizer_antitone q Set.inter_subset_left)
    (pseudocentralizer_antitone q Set.inter_subset_right)

/-- **(P8, set-product form)** $C_G^q(H) C_G^q(L) \subseteq C_G^q(H \sqcap L)$. -/
theorem mul_pseudocentralizer_subset_pseudocentralizer_inf (H L : Subgroup G) :
    (pseudocentralizer q (H : Set G) : Set G) * (pseudocentralizer q (L : Set G) : Set G) ⊆
      pseudocentralizer q ((H ⊓ L : Subgroup G) : Set G) :=
  (mul_subset (le_sup_left : pseudocentralizer q (H : Set G) ≤ _)
    (le_sup_right : pseudocentralizer q (L : Set G) ≤ _)).trans
      (sup_pseudocentralizer_le_pseudocentralizer_inf q H L)

/-- Double-pseudocentralizer containment: $H \le C_G^q(C_G^q(H))$. -/
theorem le_pseudocentralizer_pseudocentralizer (H : Subgroup G) :
    H ≤ pseudocentralizer q (pseudocentralizer q (H : Set G) : Set G) :=
  fun _ hh ↦ (mem_pseudocentralizer_iff q _).mpr fun _ hg ↦
    ((mem_pseudocentralizer_iff q _).mp hg _ hh).symm

/-- Triple pseudocentralizer stabilizes: $C_G^q(C_G^q(C_G^q(S))) = C_G^q(S)$. -/
theorem pseudocentralizer_pseudocentralizer_pseudocentralizer :
    pseudocentralizer q (pseudocentralizer q (pseudocentralizer q S : Set G) : Set G) =
      pseudocentralizer q S := by
  refine le_antisymm ?_ (le_pseudocentralizer_pseudocentralizer q (pseudocentralizer q S))
  refine fun _ hg ↦ (mem_pseudocentralizer_iff q S).mpr fun s hs ↦ ?_
  have hs_mem : s ∈ pseudocentralizer q (pseudocentralizer q S : Set G) :=
    (mem_pseudocentralizer_iff q _).mpr fun _ hx ↦
      ((mem_pseudocentralizer_iff q S).mp hx s hs).symm
  exact (mem_pseudocentralizer_iff q _).mp hg s hs_mem

end Pseudocentralizer

end Subgroup

namespace GroupExtension

section Cardinality

private lemma natCard_eq_mul_of_surjective {A B : Type*} [Group A] [Group B]
    {φ : A →* B} (hφ : Function.Surjective φ) :
    Nat.card A = Nat.card φ.ker * Nat.card B := by
  have hfiber : ∀ b : B, {a : A // φ a = b} ≃ φ.ker := fun b ↦
    (Equiv.subtypeEquivRight (fun a ↦ by simp)).trans (MonoidHom.fiberEquivKerOfSurjective hφ b)
  have hbij : A ≃ B × φ.ker := (Equiv.sigmaFiberEquiv φ).symm.trans
    ((Equiv.sigmaCongrRight hfiber).trans (Equiv.sigmaEquivProd B φ.ker))
  simpa only [Nat.card_prod, mul_comm] using Nat.card_congr hbij

/-- Subgroup cardinality decomposition in a group extension $1 \to G_1 \to G \to G_2 \to 1$ via
`Nat.card` for arbitrary groups. -/
theorem natCard_subgroup_eq_mul {G₁ G G₂ : Type*} [Group G₁] [Group G] [Group G₂]
    (E : GroupExtension G₁ G G₂) (H : Subgroup G) :
    Nat.card H =
      Nat.card ↥((H ⊓ E.rightHom.ker).comap E.inl) * Nat.card ↥(H.map E.rightHom) := by
  let φ : H →* H.map E.rightHom := E.rightHom.subgroupMap H
  have hker_eq : (H ⊓ E.rightHom.ker).comap E.inl = H.comap E.inl := by
    ext x; simp only [Subgroup.mem_comap, Subgroup.mem_inf, MonoidHom.mem_ker, E.rightHom_inl,
      and_true]
  let f : ↥(H.comap E.inl) →* φ.ker :=
    { toFun := fun ⟨n, hn⟩ ↦ ⟨⟨E.inl n, hn⟩, Subtype.ext (E.rightHom_inl n)⟩
      map_one' := Subtype.ext (Subtype.ext (map_one E.inl))
      map_mul' := fun ⟨a, _⟩ ⟨b, _⟩ ↦ Subtype.ext (Subtype.ext (map_mul E.inl a b)) }
  have hf_bij : Function.Bijective f :=
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (E.inl_injective (congrArg (fun u ↦ (u.val : G)) h)),
      fun ⟨⟨x, hxH⟩, hxker⟩ ↦ by
        have hmem : x ∈ E.inl.range := E.range_inl_eq_ker_rightHom ▸
          congrArg Subtype.val (MonoidHom.mem_ker.mp hxker)
        obtain ⟨n, rfl⟩ := hmem; exact ⟨⟨n, hxH⟩, rfl⟩⟩
  rw [natCard_eq_mul_of_surjective (MonoidHom.subgroupMap_surjective E.rightHom H), hker_eq,
    Nat.card_congr (MulEquiv.ofBijective f hf_bij).toEquiv]

/-- **(P4)** $\lvert C_G^{\pi}(H) \rvert = \lvert G_1 \rvert \cdot \lvert C_{G_2}(\pi(H)) \rvert$
in any group extension via `Nat.card`. -/
theorem natCard_pseudocentralizer {G₁ G G₂ : Type*} [Group G₁] [Group G] [Group G₂]
    (E : GroupExtension G₁ G G₂) (H : Subgroup G) :
    Nat.card ↥(Subgroup.pseudocentralizer E.rightHom (H : Set G)) =
      Nat.card G₁ * Nat.card ↥(Subgroup.centralizer (H.map E.rightHom : Set G₂)) := by
  let P := Subgroup.pseudocentralizer E.rightHom (H : Set G)
  have hP_eq := natCard_subgroup_eq_mul E P
  have hinf_eq : (P ⊓ E.rightHom.ker).comap E.inl = ⊤ := by
    rw [inf_of_le_right (Subgroup.ker_le_pseudocentralizer E.rightHom (H : Set G)),
      ← E.range_inl_eq_ker_rightHom]
    ext n; simp only [Subgroup.mem_comap, MonoidHom.mem_range, exists_apply_eq_apply,
      Subgroup.mem_top]
  rwa [hinf_eq, Subgroup.card_top,
    Subgroup.map_pseudocentralizer_eq_centralizer_map E.rightHom E.rightHom_surjective H] at hP_eq

end Cardinality

end GroupExtension

/-! ### 2. Pseudo Chermak–Delgado Measure, Maximizing Predicate, Carrier, and Modular Lattice -/

namespace Subgroup

section PseudoMeasureDef

variable {G K : Type*} [Group G] [Group K] (q : G →* K)

/-- The **pseudo Chermak–Delgado measure** $m_G^q(H) = \lvert H \rvert \cdot \lvert C_G^q(H) \rvert$
of $H \le G$ relative to $q : G \to K$. -/
@[expose] noncomputable def pseudoChermakDelgadoMeasure (H : Subgroup G) : ℕ :=
  Nat.card H * Nat.card ↥(pseudocentralizer q (H : Set G))

/-- Definitional expansion of `Subgroup.pseudoChermakDelgadoMeasure`. -/
theorem pseudoChermakDelgadoMeasure_def (H : Subgroup G) :
    H.pseudoChermakDelgadoMeasure q =
      Nat.card H * Nat.card ↥(pseudocentralizer q (H : Set G)) := rfl

/-- The pseudo Chermak–Delgado measure of $\bot \le G$ equals $\lvert G \rvert$. -/
@[simp, grind =]
theorem pseudoChermakDelgadoMeasure_bot :
    (⊥ : Subgroup G).pseudoChermakDelgadoMeasure q = Nat.card G := by
  rw [pseudoChermakDelgadoMeasure_def, pseudocentralizer_bot, Subgroup.card_bot, one_mul,
    Subgroup.card_top]

/-- On finite $G$, $m_G(H) \le m_G^q(H)$. -/
theorem chermakDelgadoMeasure_le_pseudoChermakDelgadoMeasure [Finite G] (H : Subgroup G) :
    H.chermakDelgadoMeasure ≤ H.pseudoChermakDelgadoMeasure q := by
  rw [chermakDelgadoMeasure_def, pseudoChermakDelgadoMeasure_def]
  have hle := centralizer_le_pseudocentralizer q (H : Set G)
  exact Nat.mul_le_mul_left _
    (Nat.card_le_card_of_injective (inclusion hle) (inclusion_injective hle))

/-- Every subgroup $H$ of finite $G$ has positive pseudo Chermak–Delgado measure. -/
theorem pseudoChermakDelgadoMeasure_pos [Finite G] (H : Subgroup G) :
    0 < H.pseudoChermakDelgadoMeasure q := Nat.mul_pos Nat.card_pos Nat.card_pos

/-- Double-pseudocentralizer monotonicity on finite $G$: $m_G^q(H) \le m_G^q(C_G^q(H))$. -/
theorem pseudoChermakDelgadoMeasure_le_pseudocentralizer [Finite G] (H : Subgroup G) :
    H.pseudoChermakDelgadoMeasure q ≤
      (pseudocentralizer q (H : Set G)).pseudoChermakDelgadoMeasure q := by
  rw [pseudoChermakDelgadoMeasure_def, pseudoChermakDelgadoMeasure_def, mul_comm (Nat.card H)]
  have hle := le_pseudocentralizer_pseudocentralizer q H
  exact Nat.mul_le_mul_left _
    (Nat.card_le_card_of_injective (inclusion hle) (inclusion_injective hle))

/-- Equality $m_G^q(C_G^q(H)) = m_G^q(H)$ holds iff $C_G^q(C_G^q(H)) = H$. -/
theorem pseudoChermakDelgadoMeasure_pseudocentralizer_eq_iff [Finite G] (H : Subgroup G) :
    (pseudocentralizer q (H : Set G)).pseudoChermakDelgadoMeasure q =
        H.pseudoChermakDelgadoMeasure q ↔
      pseudocentralizer q (pseudocentralizer q (H : Set G) : Set G) = H := by
  have hle := le_pseudocentralizer_pseudocentralizer q H
  refine ⟨fun heq ↦ ?_, fun hpp ↦ ?_⟩
  · rw [pseudoChermakDelgadoMeasure_def, pseudoChermakDelgadoMeasure_def,
      mul_comm (Nat.card ↥(pseudocentralizer q (H : Set G)))] at heq
    exact (eq_of_le_of_natCard_eq hle
      (Nat.eq_of_mul_eq_mul_right Nat.card_pos heq).symm).symm
  · rw [pseudoChermakDelgadoMeasure_def, pseudoChermakDelgadoMeasure_def, hpp, mul_comm]

/-- **Supermodularity**: $m_G^q(H) \cdot m_G^q(L) \le m_G^q(H \sqcup L) \cdot m_G^q(H \sqcap L)$.
-/
theorem pseudoChermakDelgadoMeasure_mul_le [Finite G] (H L : Subgroup G) :
    H.pseudoChermakDelgadoMeasure q * L.pseudoChermakDelgadoMeasure q ≤
      (H ⊔ L).pseudoChermakDelgadoMeasure q * (H ⊓ L).pseudoChermakDelgadoMeasure q := by
  let PH := pseudocentralizer q (H : Set G)
  let PL := pseudocentralizer q (L : Set G)
  have h3 : Nat.card ↥(PH ⊔ PL) ≤
      Nat.card ↥(pseudocentralizer q ((H ⊓ L : Subgroup G) : Set G)) :=
    Nat.card_le_card_of_injective
      (inclusion (sup_pseudocentralizer_le_pseudocentralizer_inf q H L)) (inclusion_injective _)
  calc H.pseudoChermakDelgadoMeasure q * L.pseudoChermakDelgadoMeasure q
      = (Nat.card H * Nat.card L) * (Nat.card PH * Nat.card PL) := by
          rw [pseudoChermakDelgadoMeasure_def, pseudoChermakDelgadoMeasure_def]; ac_rfl
    _ ≤ (Nat.card ↥(H ⊔ L) * Nat.card ↥(H ⊓ L)) * (Nat.card ↥(PH ⊔ PL) * Nat.card ↥(PH ⊓ PL)) :=
          Nat.mul_le_mul (card_mul_card_le_card_sup_mul_card_inf H L)
            (card_mul_card_le_card_sup_mul_card_inf PH PL)
    _ ≤ (Nat.card ↥(H ⊔ L) * Nat.card ↥(H ⊓ L)) *
          (Nat.card ↥(pseudocentralizer q ((H ⊓ L : Subgroup G) : Set G)) *
            Nat.card ↥(pseudocentralizer q ((H ⊔ L : Subgroup G) : Set G))) := by
          rw [pseudocentralizer_sup q H L]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = (H ⊔ L).pseudoChermakDelgadoMeasure q * (H ⊓ L).pseudoChermakDelgadoMeasure q := by
          rw [pseudoChermakDelgadoMeasure_def, pseudoChermakDelgadoMeasure_def]; ac_rfl

end PseudoMeasureDef

end Subgroup

namespace Group

section MaxPseudoMeasure

variable {G K : Type*} [Group G] [Group K] (q : G →* K) [Finite G]

/-- The **maximum pseudo Chermak–Delgado measure** $m^{*,q}(G) = \max_{H \le G} m_G^q(H)$. -/
@[expose] noncomputable def maxPseudoChermakDelgadoMeasure : ℕ := by
  classical
  exact (Fintype.ofFinite (Subgroup G)).elems.sup (Subgroup.pseudoChermakDelgadoMeasure q)

/-- Definitional expansion of `Group.maxPseudoChermakDelgadoMeasure`. -/
theorem maxPseudoChermakDelgadoMeasure_def :
    maxPseudoChermakDelgadoMeasure q = by
      classical
      exact (Fintype.ofFinite (Subgroup G)).elems.sup (Subgroup.pseudoChermakDelgadoMeasure q) :=
  rfl

/-- Every subgroup $H \le G$ satisfies $m_G^q(H) \le m^{*,q}(G)$. -/
theorem pseudoChermakDelgadoMeasure_le_max (H : Subgroup G) :
    H.pseudoChermakDelgadoMeasure q ≤ maxPseudoChermakDelgadoMeasure q := by
  rw [maxPseudoChermakDelgadoMeasure_def]; classical
  exact Finset.le_sup (f := Subgroup.pseudoChermakDelgadoMeasure q)
    ((Fintype.ofFinite (Subgroup G)).complete H)

/-- Every finite group $G$ possesses a subgroup attaining $m^{*,q}(G)$. -/
theorem exists_pseudoChermakDelgadoMeasure_eq_max :
    ∃ H : Subgroup G, H.pseudoChermakDelgadoMeasure q = maxPseudoChermakDelgadoMeasure q := by
  rw [maxPseudoChermakDelgadoMeasure_def]; classical
  let inst := Fintype.ofFinite (Subgroup G)
  obtain ⟨H, _, hH⟩ := Finset.exists_mem_eq_sup inst.elems ⟨⊥, inst.complete ⊥⟩
    (Subgroup.pseudoChermakDelgadoMeasure q)
  exact ⟨H, hH.symm⟩

/-- The maximum pseudo Chermak–Delgado measure is strictly positive. -/
theorem maxPseudoChermakDelgadoMeasure_pos : 0 < maxPseudoChermakDelgadoMeasure q :=
  lt_of_lt_of_le (Subgroup.pseudoChermakDelgadoMeasure_pos q ⊥)
    (pseudoChermakDelgadoMeasure_le_max q ⊥)

/-- Comparison $m^*(G) \le m^{*,q}(G)$. -/
theorem maxChermakDelgadoMeasure_le_maxPseudoChermakDelgadoMeasure :
    maxChermakDelgadoMeasure G ≤ maxPseudoChermakDelgadoMeasure q := by
  obtain ⟨H, hH⟩ := exists_chermakDelgadoMeasure_eq_max G
  exact hH ▸ (H.chermakDelgadoMeasure_le_pseudoChermakDelgadoMeasure q).trans
    (pseudoChermakDelgadoMeasure_le_max q H)

end MaxPseudoMeasure

end Group

namespace Subgroup

section IsPseudoChermakDelgadoDef

variable {G K : Type*} [Group G] [Group K] (q : G →* K) [Finite G]

/-- A subgroup $H \le G$ is **pseudo Chermak–Delgado** relative to $q$ if
$m_G^q(H) = m^{*,q}(G)$. -/
@[expose] def IsPseudoChermakDelgado (H : Subgroup G) : Prop :=
  H.pseudoChermakDelgadoMeasure q = Group.maxPseudoChermakDelgadoMeasure q

/-- Definitional expansion of `Subgroup.IsPseudoChermakDelgado`. -/
theorem isPseudoChermakDelgado_def (H : Subgroup G) :
    H.IsPseudoChermakDelgado q =
      (H.pseudoChermakDelgadoMeasure q = Group.maxPseudoChermakDelgadoMeasure q) := rfl

variable {q} in
/-- Equivalence characterization of `Subgroup.IsPseudoChermakDelgado`. -/
@[simp, grind =]
theorem isPseudoChermakDelgado_iff {H : Subgroup G} :
    H.IsPseudoChermakDelgado q ↔
      H.pseudoChermakDelgadoMeasure q = Group.maxPseudoChermakDelgadoMeasure q := Iff.rfl

variable {q} in
/-- Characterization of pseudo Chermak–Delgado subgroups by pairwise measure dominance. -/
theorem isPseudoChermakDelgado_iff_forall_le {H : Subgroup G} :
    H.IsPseudoChermakDelgado q ↔
      ∀ L : Subgroup G, L.pseudoChermakDelgadoMeasure q ≤ H.pseudoChermakDelgadoMeasure q := by
  rw [isPseudoChermakDelgado_iff]
  refine ⟨fun hH L ↦ hH ▸ Group.pseudoChermakDelgadoMeasure_le_max q L, fun hle ↦ ?_⟩
  obtain ⟨M, hM⟩ := Group.exists_pseudoChermakDelgadoMeasure_eq_max q
  exact le_antisymm (Group.pseudoChermakDelgadoMeasure_le_max q H) (hM ▸ hle M)

end IsPseudoChermakDelgadoDef

end Subgroup

/-- Bundled carrier of **pseudo Chermak–Delgado subgroups** $\mathcal{PCD}_q(G)$. -/
@[ext]
structure PseudoChermakDelgado {G K : Type*} [Group G] [Group K] (q : G →* K) [Finite G] where
  /-- The underlying subgroup of $G$. -/
  toSubgroup : Subgroup G
  /-- Proof that the underlying subgroup maximizes $m_G^q$. -/
  isPseudoChermakDelgado' : toSubgroup.IsPseudoChermakDelgado q

namespace PseudoChermakDelgado

section CarrierAPI

variable {G K : Type*} [Group G] [Group K] {q : G →* K} [Finite G]

/-- The forgetful projection from `PseudoChermakDelgado q` to `Subgroup G` is injective. -/
theorem toSubgroup_injective :
    Function.Injective (toSubgroup : PseudoChermakDelgado q → Subgroup G) := by
  rintro ⟨H₁, _⟩ ⟨H₂, _⟩ h; cases h; rfl

/-- Equality on `PseudoChermakDelgado q` reduces to equality of underlying subgroups. -/
@[simp, grind =]
theorem toSubgroup_inj {H L : PseudoChermakDelgado q} : H.toSubgroup = L.toSubgroup ↔ H = L :=
  toSubgroup_injective.eq_iff

/-- Every `H : PseudoChermakDelgado q` satisfies `Subgroup.IsPseudoChermakDelgado q`. -/
theorem isPseudoChermakDelgado (H : PseudoChermakDelgado q) :
    H.toSubgroup.IsPseudoChermakDelgado q := H.isPseudoChermakDelgado'

/-- Underlying-set membership on `PseudoChermakDelgado q`. -/
instance instSetLike : SetLike (PseudoChermakDelgado q) G where
  coe H := H.toSubgroup; coe_injective _ _ h := toSubgroup_injective (SetLike.coe_injective h)

/-- Inclusion partial order on `PseudoChermakDelgado q`. -/
instance instPartialOrder : PartialOrder (PseudoChermakDelgado q) :=
  PartialOrder.ofSetLike (PseudoChermakDelgado q)

/-- `PseudoChermakDelgado q` forms a `SubgroupClass` of $G$. -/
instance instSubgroupClass : SubgroupClass (PseudoChermakDelgado q) G where
  mul_mem {H} := H.toSubgroup.mul_mem; one_mem H := H.toSubgroup.one_mem
  inv_mem {H} := H.toSubgroup.inv_mem

/-- Coercion from `PseudoChermakDelgado q` to `Subgroup G`. -/
instance instCoeOutSubgroup : CoeOut (PseudoChermakDelgado q) (Subgroup G) where
  coe := toSubgroup

/-- Element membership in `H.toSubgroup` agrees with membership in `H`. -/
@[simp, grind =]
theorem mem_toSubgroup {H : PseudoChermakDelgado q} {x : G} : x ∈ H.toSubgroup ↔ x ∈ H := Iff.rfl

/-- Coercion of `H.toSubgroup` to `Set G` agrees with the coercion of `H`. -/
@[simp]
theorem coe_toSubgroup (H : PseudoChermakDelgado q) : (H.toSubgroup : Set G) = (H : Set G) := rfl

/-- Order comparison on `PseudoChermakDelgado q` is inherited from `Subgroup G`. -/
@[simp, grind =]
theorem toSubgroup_le {H L : PseudoChermakDelgado q} :
    H.toSubgroup ≤ L.toSubgroup ↔ H ≤ L := Iff.rfl

/-- Strict order comparison on `PseudoChermakDelgado q` is inherited from `Subgroup G`. -/
@[simp, grind =]
theorem toSubgroup_lt {H L : PseudoChermakDelgado q} :
    H.toSubgroup < L.toSubgroup ↔ H < L := Iff.rfl

/-- Canonical order embedding from `PseudoChermakDelgado q` into `Subgroup G`. -/
@[expose] def toSubgroupOrderEmbedding : PseudoChermakDelgado q ↪o Subgroup G where
  toFun := toSubgroup; inj' := toSubgroup_injective; map_rel_iff' := Iff.rfl

/-- Definitional expansion of `PseudoChermakDelgado.toSubgroupOrderEmbedding`. -/
theorem toSubgroupOrderEmbedding_def :
    (toSubgroupOrderEmbedding : PseudoChermakDelgado q ↪o Subgroup G) =
      ⟨⟨toSubgroup, toSubgroup_injective⟩, Iff.rfl⟩ := rfl

/-- Evaluation of `toSubgroupOrderEmbedding` returns the underlying subgroup. -/
@[simp, grind =]
theorem toSubgroupOrderEmbedding_apply (H : PseudoChermakDelgado q) :
    toSubgroupOrderEmbedding H = H.toSubgroup := rfl

/-- `PseudoChermakDelgado q` is nonempty for every finite group $G$ and homomorphism $q$. -/
instance instNonempty : Nonempty (PseudoChermakDelgado q) :=
  let ⟨H, hH⟩ := Group.exists_pseudoChermakDelgadoMeasure_eq_max q; ⟨⟨H, hH⟩⟩

/-- `PseudoChermakDelgado q` is finite for every finite group $G$ and homomorphism $q$. -/
instance instFinite : Finite (PseudoChermakDelgado q) :=
  Finite.of_injective toSubgroup toSubgroup_injective

end CarrierAPI

end PseudoChermakDelgado

namespace Subgroup

section LatticeAndDuality

variable {G K : Type*} [Group G] [Group K] {q : G →* K} [Finite G]

private lemma pseudoChermakDelgado_sup_inf_eq {H L : Subgroup G}
    (hH : H.IsPseudoChermakDelgado q) (hL : L.IsPseudoChermakDelgado q) :
    (H ⊔ L).IsPseudoChermakDelgado q ∧ (H ⊓ L).IsPseudoChermakDelgado q ∧
      Nat.card H * Nat.card L = Nat.card ↥(H ⊔ L) * Nat.card ↥(H ⊓ L) := by
  -- Step 1: Force equality in the supermodular inequality to show `H ⊔ L` and `H ⊓ L` are maximal.
  have hm_pos := Group.maxPseudoChermakDelgadoMeasure_pos q
  have hsup_le := Group.pseudoChermakDelgadoMeasure_le_max q (H ⊔ L)
  have hinf_le := Group.pseudoChermakDelgadoMeasure_le_max q (H ⊓ L)
  have hsuper : Group.maxPseudoChermakDelgadoMeasure q * Group.maxPseudoChermakDelgadoMeasure q ≤
      (H ⊔ L).pseudoChermakDelgadoMeasure q * (H ⊓ L).pseudoChermakDelgadoMeasure q :=
    (congrArg₂ (· * ·) hH.symm hL.symm).trans_le (pseudoChermakDelgadoMeasure_mul_le q H L)
  have hsup_eq :
      (H ⊔ L).pseudoChermakDelgadoMeasure q = Group.maxPseudoChermakDelgadoMeasure q := by
    by_contra hne
    exact (not_le_of_gt (lt_of_le_of_lt (Nat.mul_le_mul_left _ hinf_le)
      (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hsup_le hne) hm_pos))) hsuper
  have hinf_eq :
      (H ⊓ L).pseudoChermakDelgadoMeasure q = Group.maxPseudoChermakDelgadoMeasure q := by
    by_contra hne
    have hlt : (H ⊔ L).pseudoChermakDelgadoMeasure q * (H ⊓ L).pseudoChermakDelgadoMeasure q <
        Group.maxPseudoChermakDelgadoMeasure q * Group.maxPseudoChermakDelgadoMeasure q := by
      rw [hsup_eq]; exact Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hinf_le hne) hm_pos
    exact (not_le_of_gt hlt) hsuper
  -- Step 2: Deduce `Nat.card H * Nat.card L = Nat.card (H ⊔ L) * Nat.card (H ⊓ L)`.
  refine ⟨hsup_eq, hinf_eq, ?_⟩
  let PH := pseudocentralizer q (H : Set G)
  let PL := pseudocentralizer q (L : Set G)
  have hP_le : Nat.card PH * Nat.card PL ≤
      Nat.card ↥(pseudocentralizer q ((H ⊓ L : Subgroup G) : Set G)) *
        Nat.card ↥(pseudocentralizer q ((H ⊔ L : Subgroup G) : Set G)) := by
    rw [pseudocentralizer_sup q H L]
    exact (card_mul_card_le_card_sup_mul_card_inf PH PL).trans (Nat.mul_le_mul_right _
      (Nat.card_le_card_of_injective
        (inclusion (sup_pseudocentralizer_le_pseudocentralizer_inf q H L))
        (inclusion_injective _)))
  have hprod_eq : (Nat.card H * Nat.card L) * (Nat.card PH * Nat.card PL) =
      (Nat.card ↥(H ⊔ L) * Nat.card ↥(H ⊓ L)) *
        (Nat.card ↥(pseudocentralizer q ((H ⊓ L : Subgroup G) : Set G)) *
          Nat.card ↥(pseudocentralizer q ((H ⊔ L : Subgroup G) : Set G))) := by
    have lhs_eq : (Nat.card H * Nat.card L) * (Nat.card PH * Nat.card PL) =
        H.pseudoChermakDelgadoMeasure q * L.pseudoChermakDelgadoMeasure q := by
      rw [pseudoChermakDelgadoMeasure_def, pseudoChermakDelgadoMeasure_def]; ac_rfl
    have rhs_eq : (Nat.card ↥(H ⊔ L) * Nat.card ↥(H ⊓ L)) *
          (Nat.card ↥(pseudocentralizer q ((H ⊓ L : Subgroup G) : Set G)) *
            Nat.card ↥(pseudocentralizer q ((H ⊔ L : Subgroup G) : Set G))) =
        (H ⊔ L).pseudoChermakDelgadoMeasure q * (H ⊓ L).pseudoChermakDelgadoMeasure q := by
      rw [pseudoChermakDelgadoMeasure_def, pseudoChermakDelgadoMeasure_def]; ac_rfl
    rw [lhs_eq, rhs_eq, hH, hL, hsup_eq, hinf_eq]
  by_contra hcard_ne
  exact (lt_of_le_of_lt (Nat.mul_le_mul_left _ hP_le)
    (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne (card_mul_card_le_card_sup_mul_card_inf H L)
      hcard_ne) (Nat.mul_pos Nat.card_pos Nat.card_pos))).ne hprod_eq

/-- Binary joins of pseudo Chermak–Delgado subgroups are pseudo Chermak–Delgado. -/
theorem IsPseudoChermakDelgado.sup {H L : Subgroup G}
    (hH : H.IsPseudoChermakDelgado q) (hL : L.IsPseudoChermakDelgado q) :
    (H ⊔ L).IsPseudoChermakDelgado q := (pseudoChermakDelgado_sup_inf_eq hH hL).1

/-- Binary meets of pseudo Chermak–Delgado subgroups are pseudo Chermak–Delgado. -/
theorem IsPseudoChermakDelgado.inf {H L : Subgroup G}
    (hH : H.IsPseudoChermakDelgado q) (hL : L.IsPseudoChermakDelgado q) :
    (H ⊓ L).IsPseudoChermakDelgado q := (pseudoChermakDelgado_sup_inf_eq hH hL).2.1

/-- Any two pseudo Chermak–Delgado subgroups $H, L \le G$ satisfy $H L = H \sqcup L$. -/
theorem IsPseudoChermakDelgado.coe_mul_eq_sup {H L : Subgroup G}
    (hH : H.IsPseudoChermakDelgado q) (hL : L.IsPseudoChermakDelgado q) :
    (H : Set G) * (L : Set G) = ((H ⊔ L : Subgroup G) : Set G) :=
  (card_mul_card_eq_card_sup_mul_card_inf_iff H L).mp (pseudoChermakDelgado_sup_inf_eq hH hL).2.2

/-- Any two pseudo Chermak–Delgado subgroups $H, L \le G$ permute setwise: $H L = L H$. -/
theorem IsPseudoChermakDelgado.mul_comm {H L : Subgroup G}
    (hH : H.IsPseudoChermakDelgado q) (hL : L.IsPseudoChermakDelgado q) :
    (H : Set G) * (L : Set G) = (L : Set G) * (H : Set G) :=
  mul_comm_set_of_coe_mul_eq_sup (hH.coe_mul_eq_sup hL)

/-- If $H \le G$ is pseudo Chermak–Delgado relative to $q$, then $C_G^q(H)$ is too. -/
theorem IsPseudoChermakDelgado.pseudocentralizer {H : Subgroup G}
    (hH : H.IsPseudoChermakDelgado q) :
    (Subgroup.pseudocentralizer q (H : Set G)).IsPseudoChermakDelgado q := by
  rw [isPseudoChermakDelgado_iff] at hH ⊢
  exact le_antisymm (Group.pseudoChermakDelgadoMeasure_le_max q _)
    (hH ▸ H.pseudoChermakDelgadoMeasure_le_pseudocentralizer q)

/-- Every pseudo Chermak–Delgado subgroup $H \le G$ satisfies $C_G^q(C_G^q(H)) = H$. -/
theorem IsPseudoChermakDelgado.pseudocentralizer_pseudocentralizer {H : Subgroup G}
    (hH : H.IsPseudoChermakDelgado q) :
    Subgroup.pseudocentralizer q (Subgroup.pseudocentralizer q (H : Set G) : Set G) = H := by
  refine (pseudoChermakDelgadoMeasure_pseudocentralizer_eq_iff q H).mp ?_
  rw [isPseudoChermakDelgado_iff.mp hH.pseudocentralizer, isPseudoChermakDelgado_iff.mp hH]

/-- Every pseudo Chermak–Delgado subgroup relative to $q$ contains $\ker(q)$. -/
theorem IsPseudoChermakDelgado.ker_le {H : Subgroup G} (hH : H.IsPseudoChermakDelgado q) :
    q.ker ≤ H := by
  rw [← hH.pseudocentralizer_pseudocentralizer]; exact ker_le_pseudocentralizer q _

private lemma isPseudoChermakDelgado_finset (q : G →* K) :
    ∃ S : Finset (Subgroup G), S.Nonempty ∧
      (∀ H ∈ S, H.IsPseudoChermakDelgado q) ∧
        (∀ H : Subgroup G, H.IsPseudoChermakDelgado q → H ∈ S) := by
  classical
  let instSub : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter (IsPseudoChermakDelgado q)
  obtain ⟨H₀, hH₀⟩ := Group.exists_pseudoChermakDelgadoMeasure_eq_max q
  exact ⟨S, ⟨H₀, Finset.mem_filter.mpr ⟨Finset.mem_univ H₀, hH₀⟩⟩,
    fun _ h ↦ (Finset.mem_filter.mp h).2, fun H h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ H, h⟩⟩

variable (q) in
/-- `sSup {H | H.IsPseudoChermakDelgado q}` is pseudo Chermak–Delgado. -/
theorem isPseudoChermakDelgado_sSup_all :
    (sSup {H : Subgroup G | H.IsPseudoChermakDelgado q}).IsPseudoChermakDelgado q := by
  obtain ⟨S, hS_ne, hmem, hsub⟩ := isPseudoChermakDelgado_finset q
  have heq : sSup {H : Subgroup G | H.IsPseudoChermakDelgado q} = S.sup' hS_ne id :=
    le_antisymm (sSup_le fun H hH ↦ Finset.le_sup' (f := id) (hsub H hH))
      (Finset.sup'_le hS_ne id fun H hH ↦ le_sSup (hmem H hH))
  exact heq ▸ Finset.sup'_induction (p := IsPseudoChermakDelgado q) hS_ne id
    (fun _ ha _ hb ↦ ha.sup hb) hmem

variable (q) in
/-- `sInf {H | H.IsPseudoChermakDelgado q}` is pseudo Chermak–Delgado. -/
theorem isPseudoChermakDelgado_sInf_all :
    (sInf {H : Subgroup G | H.IsPseudoChermakDelgado q}).IsPseudoChermakDelgado q := by
  obtain ⟨S, hS_ne, hmem, hsub⟩ := isPseudoChermakDelgado_finset q
  have heq : sInf {H : Subgroup G | H.IsPseudoChermakDelgado q} = S.inf' hS_ne id :=
    le_antisymm (Finset.le_inf' hS_ne id fun H hH ↦ sInf_le (hmem H hH))
      (le_sInf fun H hH ↦ Finset.inf'_le (f := id) (hsub H hH))
  exact heq ▸ Finset.inf'_induction (p := IsPseudoChermakDelgado q) hS_ne id
    (fun _ ha _ hb ↦ ha.inf hb) hmem

end LatticeAndDuality

end Subgroup

namespace PseudoChermakDelgado

section LatticeInstances

variable {G K : Type*} [Group G] [Group K] {q : G →* K} [Finite G]

/-- Binary join $H \sqcup L$ on `PseudoChermakDelgado q`. -/
instance instMax : Max (PseudoChermakDelgado q) where
  max H L := ⟨H.toSubgroup ⊔ L.toSubgroup, H.isPseudoChermakDelgado.sup L.isPseudoChermakDelgado⟩

/-- Binary meet $H \sqcap L$ on `PseudoChermakDelgado q`. -/
instance instMin : Min (PseudoChermakDelgado q) where
  min H L := ⟨H.toSubgroup ⊓ L.toSubgroup, H.isPseudoChermakDelgado.inf L.isPseudoChermakDelgado⟩

/-- Greatest element $\top$ in `PseudoChermakDelgado q`. -/
instance instTop : Top (PseudoChermakDelgado q) where
  top := ⟨sSup {H : Subgroup G | H.IsPseudoChermakDelgado q},
    Subgroup.isPseudoChermakDelgado_sSup_all q⟩

/-- Least element $\bot$ in `PseudoChermakDelgado q`. -/
instance instBot : Bot (PseudoChermakDelgado q) where
  bot := ⟨sInf {H : Subgroup G | H.IsPseudoChermakDelgado q},
    Subgroup.isPseudoChermakDelgado_sInf_all q⟩

/-- `Inhabited` instance on `PseudoChermakDelgado q` defaulted to $\bot$. -/
instance instInhabited : Inhabited (PseudoChermakDelgado q) where default := ⊥

/-- Underlying subgroup of a join in `PseudoChermakDelgado q`. -/
@[simp, grind =]
theorem toSubgroup_sup (H L : PseudoChermakDelgado q) :
    (H ⊔ L).toSubgroup = H.toSubgroup ⊔ L.toSubgroup := rfl

/-- Underlying subgroup of a meet in `PseudoChermakDelgado q`. -/
@[simp, grind =]
theorem toSubgroup_inf (H L : PseudoChermakDelgado q) :
    (H ⊓ L).toSubgroup = H.toSubgroup ⊓ L.toSubgroup := rfl

/-- The top element of `PseudoChermakDelgado q` has underlying subgroup `sSup`. -/
theorem toSubgroup_top : (⊤ : PseudoChermakDelgado q).toSubgroup =
    sSup {H : Subgroup G | H.IsPseudoChermakDelgado q} := rfl

/-- The bottom element of `PseudoChermakDelgado q` has underlying subgroup `sInf`. -/
theorem toSubgroup_bot : (⊥ : PseudoChermakDelgado q).toSubgroup =
    sInf {H : Subgroup G | H.IsPseudoChermakDelgado q} := rfl

/-- Lattice structure on `PseudoChermakDelgado q`. -/
instance instLattice : Lattice (PseudoChermakDelgado q) where
  sup := Max.max; inf := Min.min
  le_sup_left H L := toSubgroup_le.mp (le_sup_left : H.toSubgroup ≤ H.toSubgroup ⊔ L.toSubgroup)
  le_sup_right H L := toSubgroup_le.mp (le_sup_right : L.toSubgroup ≤ H.toSubgroup ⊔ L.toSubgroup)
  sup_le _ _ _ h1 h2 := toSubgroup_le.mp (sup_le (toSubgroup_le.mpr h1) (toSubgroup_le.mpr h2))
  inf_le_left H L := toSubgroup_le.mp (inf_le_left : H.toSubgroup ⊓ L.toSubgroup ≤ H.toSubgroup)
  inf_le_right H L := toSubgroup_le.mp (inf_le_right : H.toSubgroup ⊓ L.toSubgroup ≤ L.toSubgroup)
  le_inf _ _ _ h1 h2 := toSubgroup_le.mp (le_inf (toSubgroup_le.mpr h1) (toSubgroup_le.mpr h2))

/-- Bounded order structure on `PseudoChermakDelgado q`. -/
instance instBoundedOrder : BoundedOrder (PseudoChermakDelgado q) where
  le_top H := toSubgroup_le.mp (le_sSup H.isPseudoChermakDelgado)
  bot_le H := toSubgroup_le.mp (sInf_le H.isPseudoChermakDelgado)

/-- **Modularity of `PseudoChermakDelgado q`** via Dedekind's modular law. -/
instance instIsModularLattice : IsModularLattice (PseudoChermakDelgado q) where
  sup_inf_le_assoc_of_le {x y z} hxz := by
    have hded := Subgroup.inf_sup_assoc_of_le
      (y.isPseudoChermakDelgado.coe_mul_eq_sup x.isPseudoChermakDelgado).symm
      (toSubgroup_le.mpr hxz)
    have heq : (x.toSubgroup ⊔ y.toSubgroup) ⊓ z.toSubgroup =
        x.toSubgroup ⊔ (y.toSubgroup ⊓ z.toSubgroup) := by
      rw [sup_comm x.toSubgroup, inf_comm _ z.toSubgroup, ← hded, sup_comm, inf_comm z.toSubgroup]
    exact toSubgroup_le.mp heq.le

/-- Pseudocentralizer operation on bundled pseudo Chermak–Delgado subgroups. -/
@[expose] def pseudocentralizer (H : PseudoChermakDelgado q) : PseudoChermakDelgado q :=
  ⟨Subgroup.pseudocentralizer q (H.toSubgroup : Set G),
    H.isPseudoChermakDelgado.pseudocentralizer⟩

/-- Definitional expansion of `PseudoChermakDelgado.pseudocentralizer`. -/
theorem pseudocentralizer_def (H : PseudoChermakDelgado q) :
    H.pseudocentralizer = ⟨Subgroup.pseudocentralizer q (H.toSubgroup : Set G),
      H.isPseudoChermakDelgado.pseudocentralizer⟩ := rfl

/-- Underlying subgroup of `H.pseudocentralizer`. -/
@[simp, grind =]
theorem toSubgroup_pseudocentralizer (H : PseudoChermakDelgado q) :
    H.pseudocentralizer.toSubgroup = Subgroup.pseudocentralizer q (H.toSubgroup : Set G) := rfl

/-- Double pseudocentralizer is the identity on `PseudoChermakDelgado q`. -/
@[simp, grind =]
theorem pseudocentralizer_pseudocentralizer (H : PseudoChermakDelgado q) :
    H.pseudocentralizer.pseudocentralizer = H :=
  PseudoChermakDelgado.ext H.isPseudoChermakDelgado.pseudocentralizer_pseudocentralizer

/-- The pseudocentralizer operator on `PseudoChermakDelgado q` is involutive. -/
theorem pseudocentralizer_involutive : Function.Involutive (pseudocentralizer (q := q)) :=
  pseudocentralizer_pseudocentralizer

/-- Order reversal of `PseudoChermakDelgado.pseudocentralizer`. -/
@[simp, grind =]
theorem pseudocentralizer_le_pseudocentralizer_iff {H L : PseudoChermakDelgado q} :
    H.pseudocentralizer ≤ L.pseudocentralizer ↔ L ≤ H := by
  refine ⟨fun h ↦ ?_, fun h ↦
    toSubgroup_le.mp (Subgroup.pseudocentralizer_antitone q (toSubgroup_le.mpr h))⟩
  rw [← H.pseudocentralizer_pseudocentralizer, ← L.pseudocentralizer_pseudocentralizer]
  exact toSubgroup_le.mp (Subgroup.pseudocentralizer_antitone q (toSubgroup_le.mpr h))

variable (q) in
/-- **Pseudo Chermak–Delgado Duality**: involutive order anti-isomorphism
$(\mathrm{PseudoChermakDelgado}\;q)^{\mathrm{od}} \simeq_o \mathrm{PseudoChermakDelgado}\;q$.
-/
@[expose] def pseudocentralizerOrderIso :
    (PseudoChermakDelgado q)ᵒᵈ ≃o PseudoChermakDelgado q where
  toFun H := (OrderDual.ofDual H).pseudocentralizer
  invFun H := OrderDual.toDual H.pseudocentralizer
  left_inv H := congrArg OrderDual.toDual (OrderDual.ofDual H).pseudocentralizer_pseudocentralizer
  right_inv H := H.pseudocentralizer_pseudocentralizer
  map_rel_iff' {H L} := by
    change (OrderDual.ofDual H).pseudocentralizer ≤ (OrderDual.ofDual L).pseudocentralizer ↔
      OrderDual.ofDual L ≤ OrderDual.ofDual H
    exact pseudocentralizer_le_pseudocentralizer_iff

/-- Definitional expansion of `PseudoChermakDelgado.pseudocentralizerOrderIso`. -/
theorem pseudocentralizerOrderIso_def :
    pseudocentralizerOrderIso q =
      ⟨⟨fun H ↦ (OrderDual.ofDual H).pseudocentralizer,
        fun H ↦ OrderDual.toDual H.pseudocentralizer,
        fun H ↦ congrArg OrderDual.toDual (OrderDual.ofDual H).pseudocentralizer_pseudocentralizer,
        fun H ↦ H.pseudocentralizer_pseudocentralizer⟩,
        pseudocentralizer_le_pseudocentralizer_iff⟩ := rfl

/-- Evaluation of `PseudoChermakDelgado.pseudocentralizerOrderIso`. -/
@[simp, grind =]
theorem pseudocentralizerOrderIso_apply (H : (PseudoChermakDelgado q)ᵒᵈ) :
    pseudocentralizerOrderIso q H = (OrderDual.ofDual H).pseudocentralizer := rfl

/-- Evaluation of the inverse of `PseudoChermakDelgado.pseudocentralizerOrderIso`. -/
@[simp, grind =]
theorem pseudocentralizerOrderIso_symm_apply (H : PseudoChermakDelgado q) :
    (pseudocentralizerOrderIso q).symm H = OrderDual.toDual H.pseudocentralizer := rfl

/-- Pseudocentralizer maps $\top$ to $\bot$ in `PseudoChermakDelgado q`. -/
@[simp]
theorem pseudocentralizer_top : (⊤ : PseudoChermakDelgado q).pseudocentralizer = ⊥ :=
  (pseudocentralizerOrderIso q).map_bot

/-- Pseudocentralizer maps $\bot$ to $\top$ in `PseudoChermakDelgado q`. -/
@[simp]
theorem pseudocentralizer_bot : (⊥ : PseudoChermakDelgado q).pseudocentralizer = ⊤ :=
  (pseudocentralizerOrderIso q).map_top

end LatticeInstances

end PseudoChermakDelgado

/-! ### 3. Extension Formulas and Surjective Lift Isomorphism -/

namespace GroupExtension

section PseudoMeasureExtension

variable {G₁ G G₂ : Type*} [Group G₁] [Group G] [Group G₂] (E : GroupExtension G₁ G G₂)

private lemma natCard_range_inl : Nat.card ↥(E.inl.range) = Nat.card G₁ :=
  (Nat.card_congr (Equiv.ofInjective E.inl E.inl_injective)).symm

/-- Exact formula for $m_G^{\pi}(H)$ in a group extension:
$m_G^{\pi}(H) = m_{G_2}(\pi(H)) \cdot \lvert G_1 \rvert \cdot \lvert \mathrm{im}(\iota) \cap H
\rvert$. -/
theorem pseudoChermakDelgadoMeasure_eq (H : Subgroup G) :
    H.pseudoChermakDelgadoMeasure E.rightHom =
      (H.map E.rightHom).chermakDelgadoMeasure * Nat.card G₁ * Nat.card ↥(E.inl.range ⊓ H) := by
  rw [Subgroup.pseudoChermakDelgadoMeasure_def, E.natCard_subgroup_eq_mul H,
    E.natCard_pseudocentralizer H, Subgroup.chermakDelgadoMeasure_def]
  let f : ↥((H ⊓ E.rightHom.ker).comap E.inl) → ↥(E.inl.range ⊓ H) :=
    fun ⟨n, hn⟩ ↦ ⟨E.inl n, ⟨⟨n, rfl⟩, hn.1⟩⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (E.inl_injective (congrArg Subtype.val h)),
      fun ⟨_, ⟨n, rfl⟩, hxH⟩ ↦ ⟨⟨n, hxH, E.range_inl_eq_ker_rightHom ▸ ⟨n, rfl⟩⟩, rfl⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij)]; ac_rfl

/-- Inverse-image measure in a group extension:
$m_G^{\pi}(\pi^{-1}(H)) = m_{G_2}(H) \cdot \lvert G_1 \rvert^2$. -/
theorem pseudoChermakDelgadoMeasure_comap (H : Subgroup G₂) :
    (H.comap E.rightHom).pseudoChermakDelgadoMeasure E.rightHom =
      H.chermakDelgadoMeasure * Nat.card G₁ ^ 2 := by
  rw [E.pseudoChermakDelgadoMeasure_eq (H.comap E.rightHom)]
  have hmap : (H.comap E.rightHom).map E.rightHom = H :=
    Subgroup.map_comap_eq_self_of_surjective E.rightHom_surjective H
  have hker : E.inl.range ≤ H.comap E.rightHom := by
    rw [E.range_inl_eq_ker_rightHom]; exact Subgroup.ker_le_comap E.rightHom H
  rw [hmap, inf_of_le_left hker, E.natCard_range_inl, sq, mul_assoc]

/-- Maximum pseudo Chermak–Delgado measure in a finite group extension:
$m^{*,\pi}(G) = m^*(G_2) \cdot \lvert G_1 \rvert^2$. -/
theorem maxPseudoChermakDelgadoMeasure_eq [Finite G] [Finite G₂] :
    Group.maxPseudoChermakDelgadoMeasure E.rightHom =
      Group.maxChermakDelgadoMeasure G₂ * Nat.card G₁ ^ 2 := by
  have : Finite G₁ := Finite.of_injective E.inl E.inl_injective
  refine le_antisymm ?_ ?_
  · obtain ⟨K, hK⟩ := Group.exists_pseudoChermakDelgadoMeasure_eq_max E.rightHom
    rw [← hK, E.pseudoChermakDelgadoMeasure_eq K]
    have h2 : Nat.card ↥(E.inl.range ⊓ K) ≤ Nat.card G₁ := E.natCard_range_inl ▸
      Nat.card_le_card_of_injective (Subgroup.inclusion inf_le_left)
        (Subgroup.inclusion_injective _)
    rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Group.chermakDelgadoMeasure_le_max _)) h2
  · obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max G₂
    rw [← hH, ← E.pseudoChermakDelgadoMeasure_comap H]
    exact Group.pseudoChermakDelgadoMeasure_le_max E.rightHom (H.comap E.rightHom)

/-- In a finite group extension, $K \in \mathcal{PCD}_\pi(G)$ iff $\pi(K) \in \mathcal{CD}(G_2)$
and $\ker(\pi) \le K$. -/
theorem isPseudoChermakDelgado_iff_map_and_ker_le [Finite G] [Finite G₂] (K : Subgroup G) :
    K.IsPseudoChermakDelgado E.rightHom ↔
      (K.map E.rightHom).IsChermakDelgado ∧ E.rightHom.ker ≤ K := by
  have : Finite G₁ := Finite.of_injective E.inl E.inl_injective
  have hpos1 : 0 < Nat.card G₁ := Nat.card_pos
  rw [Subgroup.isPseudoChermakDelgado_iff, E.pseudoChermakDelgadoMeasure_eq K,
    E.maxPseudoChermakDelgadoMeasure_eq, Subgroup.isChermakDelgado_iff]
  refine ⟨fun heq ↦ ?_, fun ⟨hmap, hker⟩ ↦ ?_⟩
  · -- Step 1: Force equality in `m(π(K)) ≤ m*(G₂)` and `|im(ι) ∩ K| ≤ |G₁|`.
    have hm_le : (K.map E.rightHom).chermakDelgadoMeasure ≤ Group.maxChermakDelgadoMeasure G₂ :=
      Group.chermakDelgadoMeasure_le_max _
    have hinf_le : Nat.card ↥(E.inl.range ⊓ K) ≤ Nat.card G₁ := E.natCard_range_inl ▸
      Nat.card_le_card_of_injective (Subgroup.inclusion inf_le_left)
        (Subgroup.inclusion_injective _)
    have hm_eq : (K.map E.rightHom).chermakDelgadoMeasure = Group.maxChermakDelgadoMeasure G₂ := by
      by_contra hne
      have hlt : (K.map E.rightHom).chermakDelgadoMeasure * Nat.card G₁ *
            Nat.card ↥(E.inl.range ⊓ K) < Group.maxChermakDelgadoMeasure G₂ * Nat.card G₁ ^ 2 := by
        rw [sq, ← mul_assoc]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hinf_le) (Nat.mul_lt_mul_of_pos_right
          (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hm_le hne) hpos1) hpos1)
      exact hlt.ne heq
    -- Step 2: Deduce `im(ι) ∩ K = im(ι)`, hence `ker(π) ≤ K`.
    have hinf_eq : Nat.card ↥(E.inl.range ⊓ K) = Nat.card ↥(E.inl.range) := by
      rw [hm_eq, sq, ← mul_assoc] at heq
      exact (Nat.eq_of_mul_eq_mul_left
        (Nat.mul_pos (Group.maxChermakDelgadoMeasure_pos G₂) hpos1) heq).trans
        E.natCard_range_inl.symm
    exact ⟨hm_eq, E.range_inl_eq_ker_rightHom ▸
      inf_eq_left.mp (eq_of_le_of_natCard_eq inf_le_left hinf_eq)⟩
  · rw [hmap, inf_of_le_left (E.range_inl_eq_ker_rightHom ▸ hker), E.natCard_range_inl, sq,
      mul_assoc]

/-- In a finite group extension, $K \in \mathcal{PCD}_\pi(G)$ iff $K = \pi^{-1}(H)$ for some
$H \in \mathcal{CD}(G_2)$. -/
theorem isPseudoChermakDelgado_iff_exists_comap [Finite G] [Finite G₂] (K : Subgroup G) :
    K.IsPseudoChermakDelgado E.rightHom ↔
      ∃ H : Subgroup G₂, H.IsChermakDelgado ∧ K = H.comap E.rightHom := by
  rw [E.isPseudoChermakDelgado_iff_map_and_ker_le K]
  refine ⟨fun ⟨hmap, hker⟩ ↦ ⟨K.map E.rightHom, hmap, (Subgroup.comap_map_eq_self hker).symm⟩,
    fun ⟨H, hH, hK⟩ ↦ ?_⟩
  subst hK
  rw [Subgroup.map_comap_eq_self_of_surjective E.rightHom_surjective H]
  exact ⟨hH, Subgroup.ker_le_comap E.rightHom H⟩

end PseudoMeasureExtension

end GroupExtension

section SurjectiveCorrespondence

variable {G K : Type*} [Group G] [Group K] {q : G →* K} [Finite G] [Finite K]

/-- For surjective $q : G \to K$ between finite groups,
$m^{*,q}(G) = m^*(K) \cdot \lvert \ker(q) \rvert^2$. -/
theorem Group.maxPseudoChermakDelgadoMeasure_eq_of_surjective (hq : Function.Surjective q) :
    Group.maxPseudoChermakDelgadoMeasure q =
      Group.maxChermakDelgadoMeasure K * Nat.card q.ker ^ 2 := by
  simpa only [GroupExtension.ofSurjective_rightHom] using
    (GroupExtension.ofSurjective hq).maxPseudoChermakDelgadoMeasure_eq

/-- For surjective $q : G \to K$ between finite groups,
$H \in \mathcal{PCD}_q(G) \iff q(H) \in \mathcal{CD}(K) \wedge \ker(q) \le H$. -/
theorem Subgroup.isPseudoChermakDelgado_iff_map_and_ker_le (hq : Function.Surjective q)
    (H : Subgroup G) : H.IsPseudoChermakDelgado q ↔ (H.map q).IsChermakDelgado ∧ q.ker ≤ H := by
  simpa only [GroupExtension.ofSurjective_rightHom] using
    (GroupExtension.ofSurjective hq).isPseudoChermakDelgado_iff_map_and_ker_le H

/-- For surjective $q : G \to K$ between finite groups,
$H \in \mathcal{PCD}_q(G) \iff \exists L \in \mathcal{CD}(K),\, H = q^{-1}(L)$. -/
theorem Subgroup.isPseudoChermakDelgado_iff_exists_comap (hq : Function.Surjective q)
    (H : Subgroup G) :
    H.IsPseudoChermakDelgado q ↔ ∃ L : Subgroup K, L.IsChermakDelgado ∧ H = L.comap q := by
  simpa only [GroupExtension.ofSurjective_rightHom] using
    (GroupExtension.ofSurjective hq).isPseudoChermakDelgado_iff_exists_comap H

end SurjectiveCorrespondence

namespace PseudoChermakDelgado

section ComapOrderIso

variable {G K : Type*} [Group G] [Group K] {q : G →* K} [Finite G] [Finite K]

/-- Canonical order isomorphism $\mathcal{CD}(K) \simeq_o \mathcal{PCD}_q(G)$ along a surjective
homomorphism $q : G \to K$ between finite groups. -/
@[expose] def comapOrderIso (hq : Function.Surjective q) :
    ChermakDelgado K ≃o PseudoChermakDelgado q where
  toFun L := ⟨L.toSubgroup.comap q,
    (Subgroup.isPseudoChermakDelgado_iff_exists_comap hq _).mpr
      ⟨L.toSubgroup, L.isChermakDelgado, rfl⟩⟩
  invFun H := ⟨H.toSubgroup.map q,
    ((Subgroup.isPseudoChermakDelgado_iff_map_and_ker_le hq H.toSubgroup).mp
      H.isPseudoChermakDelgado).1⟩
  left_inv L := ChermakDelgado.ext (Subgroup.map_comap_eq_self_of_surjective hq L.toSubgroup)
  right_inv H := PseudoChermakDelgado.ext
    (Subgroup.comap_map_eq_self
      ((Subgroup.isPseudoChermakDelgado_iff_map_and_ker_le hq H.toSubgroup).mp
        H.isPseudoChermakDelgado).2)
  map_rel_iff' {L₁ L₂} := by
    change L₁.toSubgroup.comap q ≤ L₂.toSubgroup.comap q ↔ L₁.toSubgroup ≤ L₂.toSubgroup
    exact Subgroup.comap_le_comap_of_surjective hq

/-- Definitional expansion of `PseudoChermakDelgado.comapOrderIso`. -/
theorem comapOrderIso_def (hq : Function.Surjective q) :
    comapOrderIso hq =
      ⟨⟨fun L ↦ ⟨L.toSubgroup.comap q, (Subgroup.isPseudoChermakDelgado_iff_exists_comap hq _).mpr
          ⟨L.toSubgroup, L.isChermakDelgado, rfl⟩⟩,
        fun H ↦ ⟨H.toSubgroup.map q,
          ((Subgroup.isPseudoChermakDelgado_iff_map_and_ker_le hq H.toSubgroup).mp
            H.isPseudoChermakDelgado).1⟩,
        fun L ↦ ChermakDelgado.ext
          (Subgroup.map_comap_eq_self (by rw [MonoidHom.range_eq_top.mpr hq]; exact le_top)),
        fun H ↦ PseudoChermakDelgado.ext (Subgroup.comap_map_eq_self
          ((Subgroup.isPseudoChermakDelgado_iff_map_and_ker_le hq H.toSubgroup).mp
            H.isPseudoChermakDelgado).2)⟩,
        Subgroup.comap_le_comap_of_surjective hq⟩ := rfl

/-- Underlying subgroup of `PseudoChermakDelgado.comapOrderIso hq L`. -/
@[simp, grind =]
theorem toSubgroup_comapOrderIso (hq : Function.Surjective q) (L : ChermakDelgado K) :
    (comapOrderIso hq L).toSubgroup = L.toSubgroup.comap q := rfl

/-- Underlying subgroup of `(PseudoChermakDelgado.comapOrderIso hq).symm H`. -/
@[simp, grind =]
theorem toSubgroup_comapOrderIso_symm (hq : Function.Surjective q) (H : PseudoChermakDelgado q) :
    ((comapOrderIso hq).symm H).toSubgroup = H.toSubgroup.map q := rfl

end ComapOrderIso

end PseudoChermakDelgado

/-! ### 4. Separation Witness on $\mathrm{Sym}(\mathrm{Fin}\, 3)$ via Sign -/

section Witness

/-- On $\mathrm{Sym}(\mathrm{Fin}\, 3)$ relative to `Equiv.Perm.sign`,
$m^{*,\mathrm{sgn}}(S_3) = 36$. -/
theorem Group.maxPseudoChermakDelgadoMeasure_perm_fin_three_sign :
    Group.maxPseudoChermakDelgadoMeasure (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) = 36 := by
  let q : Equiv.Perm (Fin 3) →* ℤˣ := Equiv.Perm.sign
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hmeas : ∀ H : Subgroup (Equiv.Perm (Fin 3)),
      H.pseudoChermakDelgadoMeasure q = Nat.card H * 6 := fun H ↦ by
    rw [Subgroup.pseudoChermakDelgadoMeasure_def,
      Subgroup.pseudocentralizer_eq_top_of_isMulCommutative, Subgroup.card_top, hcardS3]
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH⟩ := Group.exists_pseudoChermakDelgadoMeasure_eq_max q
    rw [← hH, hmeas H]
    exact Nat.mul_le_mul_right 6
      (hcardS3 ▸ Nat.card_le_card_of_injective H.subtype Subtype.val_injective)
  · have htop : (⊤ : Subgroup (Equiv.Perm (Fin 3))).pseudoChermakDelgadoMeasure q = 36 := by
      rw [hmeas ⊤, Subgroup.card_top, hcardS3]
    exact htop ▸ Group.pseudoChermakDelgadoMeasure_le_max q ⊤

/-- $\top \le \mathrm{Sym}(\mathrm{Fin}\, 3)$ is pseudo Chermak–Delgado relative to
`Equiv.Perm.sign`. -/
theorem Subgroup.isPseudoChermakDelgado_top_perm_fin_three_sign :
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsPseudoChermakDelgado
      (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) := by
  rw [Subgroup.isPseudoChermakDelgado_iff,
    Group.maxPseudoChermakDelgadoMeasure_perm_fin_three_sign,
    Subgroup.pseudoChermakDelgadoMeasure_def,
    Subgroup.pseudocentralizer_eq_top_of_isMulCommutative, Subgroup.card_top,
    Nat.card_perm, Nat.card_fin]
  decide

/-- Separation witness showing $\mathcal{PCD}_{\mathrm{sgn}}(S_3) \nsubseteq \mathcal{CD}(S_3)$:
$\top \le \mathrm{Sym}(\mathrm{Fin}\, 3)$ is pseudo Chermak–Delgado relative to `Equiv.Perm.sign`,
whereas $\top \notin \mathcal{CD}(S_3)$. -/
theorem Subgroup.isPseudoChermakDelgado_top_and_not_isChermakDelgado_perm_fin_three_sign :
    (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsPseudoChermakDelgado
        (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ) ∧
      ¬ (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsChermakDelgado :=
  ⟨Subgroup.isPseudoChermakDelgado_top_perm_fin_three_sign,
    Subgroup.not_isChermakDelgado_top_perm_fin_three⟩

end Witness

end
