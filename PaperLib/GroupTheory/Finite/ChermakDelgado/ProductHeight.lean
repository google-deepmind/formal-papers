module

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
public import PaperLib.Order.Lattice.ModularIntervalLength
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

/-!
# Chermak–Delgado Direct Products, Height Duality, and Concrete Witnesses

Direct-product decomposition, relative subgroup measure formulas, Jordan–Hölder height and depth
duality on `ChermakDelgado G`, and concrete witnesses for the quaternion group $Q_8$ and the
alternating group $A_4$:

- **Equality in supermodularity and relative/extremal API**: Isaacs's equality criterion for the
  Chermak–Delgado supermodular inequality (`Subgroup.chermakDelgadoMeasure_mul_eq_iff`), relative
  centralizers and measures in a subgroup (`Subgroup.map_centralizer_subgroupOf`,
  `Subgroup.map_center_subgroupOf`, `Subgroup.chermakDelgadoMeasure_subgroupOf`), abelian and
  top-maximizing characterizations (`Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative`,
  `Group.chermakDelgadoMax_eq_top_iff`, `Group.chermakDelgadoMin_eq_center_of_top`,
  `Group.maxChermakDelgadoMeasure_eq_card_mul_center_of_top`), and isomorphism functoriality
  (`ChermakDelgado.orderIsoOfMulEquiv`).
- **Brewster–Wilcox direct product theorem**: centralizer and measure factorization in direct
  products (`Subgroup.centralizer_prod_eq`, `Subgroup.chermakDelgadoMeasure_prod`,
  `Group.maxChermakDelgadoMeasure_prod`), complete classification of Chermak–Delgado subgroups of
  $G_1 \times G_2$ (`Subgroup.isChermakDelgado_prod_iff`,
  `Subgroup.isChermakDelgado_prod_mk_iff`), and the canonical lattice isomorphism
  `ChermakDelgado.prodOrderIso`.
- **Height, coheight, maximal chains, atoms, and coatoms**: finiteness, interval-length
  identification, height–coheight complementarity, Jordan–Hölder composition-series length
  identities, centralizer duality exchanging `Order.height`/`Order.coheight` and atoms/coatoms,
  covering-step increment and descent, low-height characterizations ($0$, $1$, $2$), and
  isomorphism invariance.
- **Concrete witnesses**: in $Q_8 = \mathrm{QuaternionGroup}\;2$, $m^*(Q_8) = 16$,
  $\mathcal{CD}(Q_8) = [Z(Q_8), Q_8]$ has cardinality $5$ and height $2$; in $A_4$, the whole
  group does not belong to $\mathcal{CD}(A_4)$.

## Main declarations

- `Subgroup.chermakDelgadoMeasure_mul_eq_iff`, `Subgroup.map_centralizer_subgroupOf`,
  `Subgroup.map_center_subgroupOf`, `Subgroup.chermakDelgadoMeasure_subgroupOf`,
  `Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative`,
  `Group.chermakDelgadoMax_eq_top_iff`, `Group.chermakDelgadoMin_eq_center_of_top`,
  `Group.maxChermakDelgadoMeasure_eq_card_mul_center_of_top`, `ChermakDelgado.orderIsoOfMulEquiv`.
- `Subgroup.centralizer_prod_eq`, `Subgroup.chermakDelgadoMeasure_prod`,
  `Group.maxChermakDelgadoMeasure_prod`, `Subgroup.isChermakDelgado_prod_iff`,
  `Subgroup.isChermakDelgado_prod_mk_iff`, `ChermakDelgado.prodOrderIso`.
- `ChermakDelgado.height_lt_top`, `ChermakDelgado.coheight_lt_top`,
  `ChermakDelgado.height_eq_intervalLength`, `ChermakDelgado.coheight_eq_intervalLength`,
  `ChermakDelgado.height_add_coheight`, `ChermakDelgado.height_top_eq_coheight_bot`,
  `ChermakDelgado.height_eq_length_of_compositionSeries`,
  `ChermakDelgado.coheight_eq_length_of_compositionSeries`,
  `ChermakDelgado.height_centralizer`, `ChermakDelgado.coheight_centralizer`,
  `ChermakDelgado.isAtom_iff_height_eq_one`, `ChermakDelgado.isCoatom_iff_coheight_eq_one`,
  `ChermakDelgado.isAtom_centralizer_iff_isCoatom`,
  `ChermakDelgado.isCoatom_centralizer_iff_isAtom`,
  `ChermakDelgado.height_eq_succ_of_covBy`, `ChermakDelgado.exists_covBy_of_height_eq_succ`,
  `ChermakDelgado.height_top_eq_zero_iff`,
  `ChermakDelgado.height_top_eq_zero_of_isMulCommutative`,
  `ChermakDelgado.isMulCommutative_of_top_isChermakDelgado_of_height_zero`,
  `ChermakDelgado.height_top_eq_one_iff`,
  `ChermakDelgado.height_eq_one_iff_bot_lt_and_lt_top_of_height_two`,
  `ChermakDelgado.height_orderIsoOfMulEquiv`, `ChermakDelgado.height_top_congr`.
- `Group.maxChermakDelgadoMeasure_quaternionGroup_two`,
  `Subgroup.isChermakDelgado_quaternionGroup_two_iff`,
  `ChermakDelgado.height_top_quaternionGroup_two`,
  `Subgroup.natCard_Icc_center_top_quaternionGroup_two`,
  `Subgroup.not_isChermakDelgado_top_alternatingGroup_fin_four`.

## References

* William Cocke, Ryan McCulloch, *Central Products and the Chermak-Delgado Lattice*,
  arXiv:2206.12758 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

private lemma natCard_lt_of_lt_subgroup {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hHK : H < K) : Nat.card H < Nat.card K := by
  have hsub : H.subgroupOf K < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ hHK.ne (le_antisymm hHK.le fun k hk ↦ ?_)
    have hmem : (⟨k, hk⟩ : K) ∈ H.subgroupOf K := htop ▸ Subgroup.mem_top _
    exact hmem
  have hidx0 : (H.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx1 : (H.subgroupOf K).index ≠ 1 := fun h1 ↦ hsub.ne (Subgroup.index_eq_one.mp h1)
  calc Nat.card H = Nat.card ↥(H.subgroupOf K) :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK.le).toEquiv).symm
    _ = Nat.card ↥(H.subgroupOf K) * 1 := (mul_one _).symm
    _ < Nat.card ↥(H.subgroupOf K) * (H.subgroupOf K).index :=
        Nat.mul_lt_mul_of_pos_left (by omega) Nat.card_pos
    _ = Nat.card K := (H.subgroupOf K).card_mul_index

private lemma eq_of_le_of_natCard_eq_subgroup {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K :=
  (lt_or_eq_of_le hle).resolve_left fun hlt ↦ (natCard_lt_of_lt_subgroup hlt).ne hcard

private lemma mul_eq_mul_of_le_of_le {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (heq : a * b = c * d) : a = c ∧ b = d := by
  refine ⟨by_contra fun hne ↦ ?_, by_contra fun hne ↦ ?_⟩
  · exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_ne hac hne) hb)
      (Nat.mul_le_mul_left c hbd)).ne heq
  · exact (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne hbd hne) ha)
      (Nat.mul_le_mul_right d hac)).ne heq

/-! ### 1. Equality Characterization of the Supermodular Inequality -/

namespace Subgroup

section SupermodularEquality

variable {G : Type*} [Group G] [Finite G]

/-- **Equality in the Chermak–Delgado supermodular inequality**: for any subgroups $H, K$ of a
finite group $G$, $m_G(H) m_G(K) = m_G(H \sqcup K) m_G(H \sqcap K)$ if and only if
$H K = H \sqcup K$ and $C_G(H) C_G(K) = C_G(H \sqcap K)$. -/
theorem chermakDelgadoMeasure_mul_eq_iff (H K : Subgroup G) :
    H.chermakDelgadoMeasure * K.chermakDelgadoMeasure =
        (H ⊔ K).chermakDelgadoMeasure * (H ⊓ K).chermakDelgadoMeasure ↔
      (H : Set G) * (K : Set G) = ((H ⊔ K : Subgroup G) : Set G) ∧
        (centralizer (H : Set G) : Set G) * (centralizer (K : Set G) : Set G) =
          (centralizer ((H ⊓ K : Subgroup G) : Set G) : Set G) := by
  let CH := centralizer (H : Set G)
  let CK := centralizer (K : Set G)
  let Cinf := centralizer ((H ⊓ K : Subgroup G) : Set G)
  have h1 := card_mul_card_le_card_sup_mul_card_inf H K
  have h2 := card_mul_card_le_card_sup_mul_card_inf CH CK
  have hsup_le : CH ⊔ CK ≤ Cinf := sup_centralizer_le_centralizer_inf H K
  have h3 : Nat.card ↥(CH ⊔ CK) ≤ Nat.card Cinf :=
    Nat.card_le_card_of_injective (inclusion hsup_le) (inclusion_injective hsup_le)
  have hC_le : Nat.card CH * Nat.card CK ≤ Nat.card Cinf * Nat.card ↥(CH ⊓ CK) :=
    h2.trans (Nat.mul_le_mul_right _ h3)
  have hlhs : H.chermakDelgadoMeasure * K.chermakDelgadoMeasure =
      (Nat.card H * Nat.card K) * (Nat.card CH * Nat.card CK) := by
    rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def]; ac_rfl
  have hrhs : (H ⊔ K).chermakDelgadoMeasure * (H ⊓ K).chermakDelgadoMeasure =
      (Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)) * (Nat.card Cinf * Nat.card ↥(CH ⊓ CK)) := by
    rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def, centralizer_sup H K]; ac_rfl
  rw [hlhs, hrhs]
  refine ⟨fun heq ↦ ?_, fun ⟨hHK, hCC⟩ ↦ ?_⟩
  · obtain ⟨hHK_card, hC_card⟩ := mul_eq_mul_of_le_of_le
      (Nat.mul_pos Nat.card_pos Nat.card_pos) (Nat.mul_pos Nat.card_pos Nat.card_pos)
      h1 hC_le heq
    have h2_eq : Nat.card CH * Nat.card CK = Nat.card ↥(CH ⊔ CK) * Nat.card ↥(CH ⊓ CK) :=
      le_antisymm h2 (hC_card.symm ▸ Nat.mul_le_mul_right _ h3)
    have h3_eq : Nat.card ↥(CH ⊔ CK) = Nat.card Cinf :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos (h2_eq.symm.trans hC_card)
    have hsup_eq : CH ⊔ CK = Cinf := eq_of_le_of_natCard_eq_subgroup hsup_le h3_eq
    refine ⟨(card_mul_card_eq_card_sup_mul_card_inf_iff H K).mp hHK_card, ?_⟩
    change (CH : Set G) * (CK : Set G) = (Cinf : Set G)
    rw [← hsup_eq]
    exact (card_mul_card_eq_card_sup_mul_card_inf_iff CH CK).mp h2_eq
  · have hmul_sub : (CH : Set G) * (CK : Set G) ⊆ ((CH ⊔ CK : Subgroup G) : Set G) :=
      mul_subset (le_sup_left : CH ≤ CH ⊔ CK) (le_sup_right : CK ≤ CH ⊔ CK)
    have hsup_eq : CH ⊔ CK = Cinf :=
      le_antisymm hsup_le fun x hx ↦ hmul_sub (hCC.symm ▸ hx)
    have hHK_card := (card_mul_card_eq_card_sup_mul_card_inf_iff H K).mpr hHK
    have hC_card := (card_mul_card_eq_card_sup_mul_card_inf_iff CH CK).mpr (by rw [hsup_eq, hCC])
    rw [hHK_card, hC_card, hsup_eq]

end SupermodularEquality

/-! ### 2. Relative Subgroup, Abelian, and Extremal Chermak–Delgado API -/

section RelativeSubgroup

variable {G : Type*} [Group G]

/-- The image under `A.subtype` of the centralizer of `H.subgroupOf A` inside $A$ equals
$A \sqcap C_G(H)$ whenever $H \le A$. -/
theorem map_centralizer_subgroupOf {H A : Subgroup G} (hHA : H ≤ A) :
    (centralizer ((H.subgroupOf A : Subgroup A) : Set A)).map A.subtype =
      A ⊓ centralizer (H : Set G) := by
  ext x
  simp only [mem_map, mem_centralizer_iff, SetLike.mem_coe, mem_subgroupOf, mem_inf,
    coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a.property, fun h hh ↦ ?_⟩
    exact congrArg Subtype.val (ha ⟨h, hHA hh⟩ hh)
  · rintro ⟨hxA, hcent⟩
    refine ⟨⟨x, hxA⟩, fun b hb ↦ Subtype.ext (hcent b hb), rfl⟩

/-- The image under `A.subtype` of the center of $A$ equals $A \sqcap C_G(A)$. -/
theorem map_center_subgroupOf (A : Subgroup G) :
    (center A).map A.subtype = A ⊓ centralizer (A : Set G) := by
  have hcent : center A = centralizer ((A.subgroupOf A : Subgroup A) : Set A) := by
    rw [subgroupOf_self, coe_top, centralizer_univ]
  rw [hcent, map_centralizer_subgroupOf le_rfl]

/-- Relative Chermak–Delgado measure formula: for $H \le A \le G$,
$m_A(H) = \lvert H \rvert \cdot \lvert A \cap C_G(H) \rvert$. -/
theorem chermakDelgadoMeasure_subgroupOf {H A : Subgroup G} (hHA : H ≤ A) :
    (H.subgroupOf A).chermakDelgadoMeasure =
      Nat.card H * Nat.card ↥(A ⊓ centralizer (H : Set G)) := by
  rw [chermakDelgadoMeasure_def, ← map_centralizer_subgroupOf hHA]
  exact congrArg₂ (· * ·) (Nat.card_congr (subgroupOfEquivOfLe hHA).toEquiv)
    (Nat.card_congr (equivMapOfInjective _ A.subtype A.subtype_injective).toEquiv)

end RelativeSubgroup

section AbelianAndExtremal

variable {G : Type*} [Group G] [Finite G]

/-- In a finite abelian group $G$, the unique Chermak–Delgado subgroup is $\top$. -/
theorem isChermakDelgado_iff_eq_top_of_isMulCommutative [IsMulCommutative G] {H : Subgroup G} :
    H.IsChermakDelgado ↔ H = ⊤ := by
  rw [isChermakDelgado_iff, (Group.maxChermakDelgadoMeasure_eq_sq_iff G).mpr ‹_›,
    chermakDelgadoMeasure_eq_sq_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ‹_›⟩⟩

end AbelianAndExtremal

end Subgroup

namespace Group

section ExtremalTop

variable {G : Type*} [Group G] [Finite G]

/-- The greatest Chermak–Delgado subgroup $M(G)$ equals $\top$ iff $\top \in \mathcal{CD}(G)$. -/
theorem chermakDelgadoMax_eq_top_iff :
    chermakDelgadoMax G = ⊤ ↔ (⊤ : Subgroup G).IsChermakDelgado :=
  ⟨fun h ↦ h ▸ isChermakDelgado_chermakDelgadoMax G,
    fun h ↦ eq_top_iff.mpr (le_chermakDelgadoMax h)⟩

/-- When $\top \in \mathcal{CD}(G)$, the least Chermak–Delgado subgroup $L(G)$ equals $Z(G)$. -/
theorem chermakDelgadoMin_eq_center_of_top (hG : (⊤ : Subgroup G).IsChermakDelgado) :
    chermakDelgadoMin G = Subgroup.center G := by
  rw [chermakDelgadoMin_eq_centralizer_max, chermakDelgadoMax_eq_top_iff.mpr hG, Subgroup.coe_top,
    Subgroup.centralizer_univ]

/-- When $\top \in \mathcal{CD}(G)$, the maximum Chermak–Delgado measure is
$\lvert G \rvert \cdot \lvert Z(G) \rvert$. -/
theorem maxChermakDelgadoMeasure_eq_card_mul_center_of_top
    (hG : (⊤ : Subgroup G).IsChermakDelgado) :
    maxChermakDelgadoMeasure G = Nat.card G * Nat.card ↥(Subgroup.center G) := by
  rw [← Subgroup.chermakDelgadoMeasure_top, Subgroup.isChermakDelgado_iff.mp hG]

end ExtremalTop

end Group

namespace ChermakDelgado

section MulEquivFunctoriality

variable {G G' : Type*} [Group G] [Finite G] [Group G'] [Finite G']

/-- Any group isomorphism $e : G \simeq^* G'$ induces an order isomorphism
`ChermakDelgado G ≃o ChermakDelgado G'`. -/
def orderIsoOfMulEquiv (e : G ≃* G') : ChermakDelgado G ≃o ChermakDelgado G' where
  toFun H := ⟨H.toSubgroup.map (e : G →* G'), H.isChermakDelgado.map_equiv e⟩
  invFun K := ⟨K.toSubgroup.map (e.symm : G' →* G), K.isChermakDelgado.map_equiv e.symm⟩
  left_inv H := ChermakDelgado.ext (by
    change (H.toSubgroup.map (e : G →* G')).map (e.symm : G' →* G) = H.toSubgroup
    rw [Subgroup.map_map]; simp)
  right_inv K := ChermakDelgado.ext (by
    change (K.toSubgroup.map (e.symm : G' →* G)).map (e : G →* G') = K.toSubgroup
    rw [Subgroup.map_map]; simp)
  map_rel_iff' {H K} := by
    change H.toSubgroup.map (e : G →* G') ≤ K.toSubgroup.map (e : G →* G') ↔ H ≤ K
    refine ⟨fun hle x hx ↦ ?_, fun hle ↦ Subgroup.map_mono (toSubgroup_le.mpr hle)⟩
    rcases hle (Subgroup.mem_map_of_mem (e : G →* G') hx) with ⟨y, hy, hyx⟩
    exact e.injective hyx ▸ hy

/-- Definitional expansion of `ChermakDelgado.orderIsoOfMulEquiv`. -/
theorem orderIsoOfMulEquiv_def (e : G ≃* G') :
    orderIsoOfMulEquiv e =
      { toFun := fun H ↦ ⟨H.toSubgroup.map (e : G →* G'), H.isChermakDelgado.map_equiv e⟩
        invFun := fun K ↦ ⟨K.toSubgroup.map (e.symm : G' →* G),
          K.isChermakDelgado.map_equiv e.symm⟩
        left_inv := (orderIsoOfMulEquiv e).left_inv
        right_inv := (orderIsoOfMulEquiv e).right_inv
        map_rel_iff' := (orderIsoOfMulEquiv e).map_rel_iff' } := rfl

/-- The underlying subgroup of `orderIsoOfMulEquiv e H` is the image of `H.toSubgroup` under $e$. -/
@[simp, grind =]
theorem toSubgroup_orderIsoOfMulEquiv (e : G ≃* G') (H : ChermakDelgado G) :
    (orderIsoOfMulEquiv e H).toSubgroup = H.toSubgroup.map (e : G →* G') := rfl

/-- The underlying subgroup of `(orderIsoOfMulEquiv e).symm K` is the image of `K.toSubgroup`
under $e^{-1}$. -/
@[simp, grind =]
theorem toSubgroup_orderIsoOfMulEquiv_symm (e : G ≃* G') (K : ChermakDelgado G') :
    ((orderIsoOfMulEquiv e).symm K).toSubgroup = K.toSubgroup.map (e.symm : G' →* G) := rfl

end MulEquivFunctoriality

end ChermakDelgado

/-! ### 3. Brewster–Wilcox Direct Product Theorem -/

namespace Subgroup

section DirectProduct

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

private lemma map_fst_prod (X : Subgroup G₁) (Y : Subgroup G₂) :
    (X.prod Y).map (MonoidHom.fst G₁ G₂) = X :=
  le_antisymm (map_le_iff_le_comap.mpr fun _ hp ↦ hp.1)
    fun x hx ↦ ⟨(x, 1), ⟨hx, Y.one_mem⟩, rfl⟩

private lemma map_snd_prod (X : Subgroup G₁) (Y : Subgroup G₂) :
    (X.prod Y).map (MonoidHom.snd G₁ G₂) = Y :=
  le_antisymm (map_le_iff_le_comap.mpr fun _ hp ↦ hp.2)
    fun y hy ↦ ⟨(1, y), ⟨X.one_mem, hy⟩, rfl⟩

/-- In a direct product $G_1 \times G_2$, the centralizer of any subgroup $U \le G_1 \times G_2$
splits as the direct product $C_{G_1}(\pi_1(U)) \times C_{G_2}(\pi_2(U))$. -/
theorem centralizer_prod_eq (U : Subgroup (G₁ × G₂)) :
    centralizer (U : Set (G₁ × G₂)) =
      (centralizer ((U.map (MonoidHom.fst G₁ G₂) : Subgroup G₁) : Set G₁)).prod
        (centralizer ((U.map (MonoidHom.snd G₁ G₂) : Subgroup G₂) : Set G₂)) := by
  ext ⟨x₁, x₂⟩
  simp only [mem_centralizer_iff, SetLike.mem_coe, mem_prod, mem_map, MonoidHom.coe_fst,
    MonoidHom.coe_snd]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨u₁, u₂⟩, hu, rfl⟩
      exact congrArg Prod.fst (h (u₁, u₂) hu)
    · rintro _ ⟨⟨u₁, u₂⟩, hu, rfl⟩
      exact congrArg Prod.snd (h (u₁, u₂) hu)
  · rintro ⟨h₁, h₂⟩ ⟨u₁, u₂⟩ hu
    exact Prod.ext (h₁ u₁ ⟨(u₁, u₂), hu, rfl⟩) (h₂ u₂ ⟨(u₁, u₂), hu, rfl⟩)

/-- The Chermak–Delgado measure of a product subgroup $X \times Y \le G_1 \times G_2$ factors as
$m_{G_1 \times G_2}(X \times Y) = m_{G_1}(X) \cdot m_{G_2}(Y)$. -/
@[simp, grind =]
theorem chermakDelgadoMeasure_prod (X : Subgroup G₁) (Y : Subgroup G₂) :
    (X.prod Y).chermakDelgadoMeasure = X.chermakDelgadoMeasure * Y.chermakDelgadoMeasure := by
  have hcent : centralizer ((X.prod Y : Subgroup (G₁ × G₂)) : Set (G₁ × G₂)) =
      (centralizer (X : Set G₁)).prod (centralizer (Y : Set G₂)) := by
    rw [centralizer_prod_eq, map_fst_prod, map_snd_prod]
  rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def, chermakDelgadoMeasure_def, hcent,
    Nat.card_congr (prodEquiv X Y).toEquiv, Nat.card_prod,
    Nat.card_congr (prodEquiv (centralizer (X : Set G₁)) (centralizer (Y : Set G₂))).toEquiv,
    Nat.card_prod]
  ac_rfl

private lemma chermakDelgadoMeasure_le_prod_map [Finite G₁] [Finite G₂]
    (U : Subgroup (G₁ × G₂)) :
    U.chermakDelgadoMeasure ≤
      (U.map (MonoidHom.fst G₁ G₂)).chermakDelgadoMeasure *
        (U.map (MonoidHom.snd G₁ G₂)).chermakDelgadoMeasure := by
  let U₁ := U.map (MonoidHom.fst G₁ G₂)
  let U₂ := U.map (MonoidHom.snd G₁ G₂)
  have hle : U ≤ U₁.prod U₂ := le_prod_iff.mpr ⟨le_rfl, le_rfl⟩
  have hcard : Nat.card U ≤ Nat.card U₁ * Nat.card U₂ := by
    calc Nat.card U ≤ Nat.card ↥(U₁.prod U₂) :=
          Nat.card_le_card_of_injective (inclusion hle) (inclusion_injective hle)
      _ = Nat.card U₁ * Nat.card U₂ := by
          rw [Nat.card_congr (prodEquiv U₁ U₂).toEquiv, Nat.card_prod]
  calc U.chermakDelgadoMeasure
      = Nat.card U * (Nat.card ↥(centralizer (U₁ : Set G₁)) *
          Nat.card ↥(centralizer (U₂ : Set G₂))) := by
          rw [chermakDelgadoMeasure_def, centralizer_prod_eq,
            Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod]
    _ ≤ (Nat.card U₁ * Nat.card U₂) * (Nat.card ↥(centralizer (U₁ : Set G₁)) *
          Nat.card ↥(centralizer (U₂ : Set G₂))) := Nat.mul_le_mul_right _ hcard
    _ = U₁.chermakDelgadoMeasure * U₂.chermakDelgadoMeasure := by
          rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def]; ac_rfl

end DirectProduct

end Subgroup

namespace Group

section DirectProductMax

variable (G₁ G₂ : Type*) [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]

/-- **Brewster–Wilcox maximum-measure multiplicativity**: for finite groups $G_1$ and $G_2$,
$m^*(G_1 \times G_2) = m^*(G_1) \cdot m^*(G_2)$. -/
theorem maxChermakDelgadoMeasure_prod :
    maxChermakDelgadoMeasure (G₁ × G₂) =
      maxChermakDelgadoMeasure G₁ * maxChermakDelgadoMeasure G₂ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hU⟩ := exists_chermakDelgadoMeasure_eq_max (G₁ × G₂)
    rw [← hU]
    exact (Subgroup.chermakDelgadoMeasure_le_prod_map U).trans
      (Nat.mul_le_mul (chermakDelgadoMeasure_le_max _) (chermakDelgadoMeasure_le_max _))
  · obtain ⟨X, hX⟩ := exists_chermakDelgadoMeasure_eq_max G₁
    obtain ⟨Y, hY⟩ := exists_chermakDelgadoMeasure_eq_max G₂
    rw [← hX, ← hY, ← Subgroup.chermakDelgadoMeasure_prod X Y]
    exact chermakDelgadoMeasure_le_max (X.prod Y)

end DirectProductMax

end Group

namespace Subgroup

section DirectProductClassification

variable {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]

/-- A product subgroup $X \times Y \le G_1 \times G_2$ is Chermak–Delgado iff both $X \le G_1$ and
$Y \le G_2$ are Chermak–Delgado. -/
theorem isChermakDelgado_prod_mk_iff {X : Subgroup G₁} {Y : Subgroup G₂} :
    (X.prod Y).IsChermakDelgado ↔ X.IsChermakDelgado ∧ Y.IsChermakDelgado := by
  rw [isChermakDelgado_iff, isChermakDelgado_iff, isChermakDelgado_iff,
    chermakDelgadoMeasure_prod, Group.maxChermakDelgadoMeasure_prod]
  refine ⟨fun heq ↦ mul_eq_mul_of_le_of_le X.chermakDelgadoMeasure_pos
      Y.chermakDelgadoMeasure_pos (Group.chermakDelgadoMeasure_le_max X)
      (Group.chermakDelgadoMeasure_le_max Y) heq,
    fun ⟨hX, hY⟩ ↦ congrArg₂ (· * ·) hX hY⟩

/-- **Brewster–Wilcox direct product classification**: a subgroup $U \le G_1 \times G_2$ of a
direct product of finite groups is Chermak–Delgado if and only if $U = X \times Y$ for
Chermak–Delgado subgroups $X \le G_1$ and $Y \le G_2$. -/
theorem isChermakDelgado_prod_iff {U : Subgroup (G₁ × G₂)} :
    U.IsChermakDelgado ↔
      ∃ (X : Subgroup G₁) (Y : Subgroup G₂),
        X.IsChermakDelgado ∧ Y.IsChermakDelgado ∧ U = X.prod Y := by
  refine ⟨fun hU ↦ ?_, fun ⟨X, Y, hX, hY, hXY⟩ ↦ hXY ▸ isChermakDelgado_prod_mk_iff.mpr ⟨hX, hY⟩⟩
  let U₁ := U.map (MonoidHom.fst G₁ G₂)
  let U₂ := U.map (MonoidHom.snd G₁ G₂)
  have hle : U ≤ U₁.prod U₂ := le_prod_iff.mpr ⟨le_rfl, le_rfl⟩
  have hm_eq : U.chermakDelgadoMeasure =
      Group.maxChermakDelgadoMeasure G₁ * Group.maxChermakDelgadoMeasure G₂ := by
    rw [isChermakDelgado_iff.mp hU, Group.maxChermakDelgadoMeasure_prod]
  have hprod_le : U₁.chermakDelgadoMeasure * U₂.chermakDelgadoMeasure ≤
      Group.maxChermakDelgadoMeasure G₁ * Group.maxChermakDelgadoMeasure G₂ :=
    Nat.mul_le_mul (Group.chermakDelgadoMeasure_le_max U₁) (Group.chermakDelgadoMeasure_le_max U₂)
  have hmid_eq : U₁.chermakDelgadoMeasure * U₂.chermakDelgadoMeasure =
      Group.maxChermakDelgadoMeasure G₁ * Group.maxChermakDelgadoMeasure G₂ :=
    le_antisymm hprod_le (hm_eq ▸ chermakDelgadoMeasure_le_prod_map U)
  obtain ⟨hU₁, hU₂⟩ := mul_eq_mul_of_le_of_le U₁.chermakDelgadoMeasure_pos
    U₂.chermakDelgadoMeasure_pos (Group.chermakDelgadoMeasure_le_max U₁)
    (Group.chermakDelgadoMeasure_le_max U₂) hmid_eq
  have hcard_prod : Nat.card U * (Nat.card ↥(centralizer (U₁ : Set G₁)) *
      Nat.card ↥(centralizer (U₂ : Set G₂))) =
      Nat.card ↥(U₁.prod U₂) * (Nat.card ↥(centralizer (U₁ : Set G₁)) *
        Nat.card ↥(centralizer (U₂ : Set G₂))) := by
    calc Nat.card U * (Nat.card ↥(centralizer (U₁ : Set G₁)) *
            Nat.card ↥(centralizer (U₂ : Set G₂)))
        = U.chermakDelgadoMeasure := by
            rw [chermakDelgadoMeasure_def, centralizer_prod_eq,
              Nat.card_congr (prodEquiv _ _).toEquiv, Nat.card_prod]
      _ = U₁.chermakDelgadoMeasure * U₂.chermakDelgadoMeasure := hm_eq.trans hmid_eq.symm
      _ = (Nat.card U₁ * Nat.card U₂) * (Nat.card ↥(centralizer (U₁ : Set G₁)) *
            Nat.card ↥(centralizer (U₂ : Set G₂))) := by
            rw [chermakDelgadoMeasure_def, chermakDelgadoMeasure_def]; ac_rfl
      _ = Nat.card ↥(U₁.prod U₂) * (Nat.card ↥(centralizer (U₁ : Set G₁)) *
            Nat.card ↥(centralizer (U₂ : Set G₂))) := by
            rw [Nat.card_congr (prodEquiv U₁ U₂).toEquiv, Nat.card_prod]
  have hcard_eq : Nat.card U = Nat.card ↥(U₁.prod U₂) :=
    Nat.eq_of_mul_eq_mul_right (Nat.mul_pos Nat.card_pos Nat.card_pos) hcard_prod
  exact ⟨U₁, U₂, hU₁, hU₂, eq_of_le_of_natCard_eq_subgroup hle hcard_eq⟩

end DirectProductClassification

end Subgroup

namespace ChermakDelgado

section DirectProductOrderIso

variable (G₁ G₂ : Type*) [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]

/-- **Brewster–Wilcox lattice isomorphism**: for finite groups $G_1$ and $G_2$, the Chermak–Delgado
lattice of $G_1 \times G_2$ is canonically order-isomorphic to
`ChermakDelgado G₁ × ChermakDelgado G₂`. -/
def prodOrderIso : ChermakDelgado (G₁ × G₂) ≃o ChermakDelgado G₁ × ChermakDelgado G₂ where
  toFun U :=
    (⟨U.toSubgroup.map (MonoidHom.fst G₁ G₂), by
        obtain ⟨X, Y, hX, _, hXY⟩ := Subgroup.isChermakDelgado_prod_iff.mp U.isChermakDelgado
        have h1 : (X.prod Y).map (MonoidHom.fst G₁ G₂) = X :=
          le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ hp ↦ hp.1)
            fun x hx ↦ ⟨(x, 1), ⟨hx, Y.one_mem⟩, rfl⟩
        rwa [hXY, h1]⟩,
      ⟨U.toSubgroup.map (MonoidHom.snd G₁ G₂), by
        obtain ⟨X, Y, _, hY, hXY⟩ := Subgroup.isChermakDelgado_prod_iff.mp U.isChermakDelgado
        have h2 : (X.prod Y).map (MonoidHom.snd G₁ G₂) = Y :=
          le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ hp ↦ hp.2)
            fun y hy ↦ ⟨(1, y), ⟨X.one_mem, hy⟩, rfl⟩
        rwa [hXY, h2]⟩)
  invFun p :=
    ⟨p.1.toSubgroup.prod p.2.toSubgroup,
      Subgroup.isChermakDelgado_prod_mk_iff.mpr ⟨p.1.isChermakDelgado, p.2.isChermakDelgado⟩⟩
  left_inv U := ChermakDelgado.ext (by
    obtain ⟨X, Y, _, _, hXY⟩ := Subgroup.isChermakDelgado_prod_iff.mp U.isChermakDelgado
    have h1 : (X.prod Y).map (MonoidHom.fst G₁ G₂) = X :=
      le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ hp ↦ hp.1)
        fun x hx ↦ ⟨(x, 1), ⟨hx, Y.one_mem⟩, rfl⟩
    have h2 : (X.prod Y).map (MonoidHom.snd G₁ G₂) = Y :=
      le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ hp ↦ hp.2)
        fun y hy ↦ ⟨(1, y), ⟨X.one_mem, hy⟩, rfl⟩
    change (U.toSubgroup.map (MonoidHom.fst G₁ G₂)).prod
      (U.toSubgroup.map (MonoidHom.snd G₁ G₂)) = U.toSubgroup
    rw [hXY, h1, h2])
  right_inv p := Prod.ext
    (ChermakDelgado.ext (le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ hp ↦ hp.1)
      fun x hx ↦ ⟨(x, 1), ⟨hx, p.2.toSubgroup.one_mem⟩, rfl⟩))
    (ChermakDelgado.ext (le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ hp ↦ hp.2)
      fun y hy ↦ ⟨(1, y), ⟨p.1.toSubgroup.one_mem, hy⟩, rfl⟩))
  map_rel_iff' {U V} := by
    have hfst (X : Subgroup G₁) (Y : Subgroup G₂) : (X.prod Y).map (MonoidHom.fst G₁ G₂) = X :=
      le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ hp ↦ hp.1)
        fun x hx ↦ ⟨(x, 1), ⟨hx, Y.one_mem⟩, rfl⟩
    have hsnd (X : Subgroup G₁) (Y : Subgroup G₂) : (X.prod Y).map (MonoidHom.snd G₁ G₂) = Y :=
      le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ hp ↦ hp.2)
        fun y hy ↦ ⟨(1, y), ⟨X.one_mem, hy⟩, rfl⟩
    obtain ⟨X₁, Y₁, _, _, hU⟩ := Subgroup.isChermakDelgado_prod_iff.mp U.isChermakDelgado
    obtain ⟨X₂, Y₂, _, _, hV⟩ := Subgroup.isChermakDelgado_prod_iff.mp V.isChermakDelgado
    change U.toSubgroup.map (MonoidHom.fst G₁ G₂) ≤ V.toSubgroup.map (MonoidHom.fst G₁ G₂) ∧
      U.toSubgroup.map (MonoidHom.snd G₁ G₂) ≤ V.toSubgroup.map (MonoidHom.snd G₁ G₂) ↔ U ≤ V
    refine ⟨fun ⟨h1, h2⟩ ↦ toSubgroup_le.mp ?_, fun hle ↦
      ⟨Subgroup.map_mono (toSubgroup_le.mpr hle), Subgroup.map_mono (toSubgroup_le.mpr hle)⟩⟩
    rw [hU, hV, hfst, hfst] at h1
    rw [hU, hV, hsnd, hsnd] at h2
    rw [hU, hV]
    exact Subgroup.prod_mono h1 h2

/-- Definitional expansion of `ChermakDelgado.prodOrderIso`. -/
theorem prodOrderIso_def :
    prodOrderIso G₁ G₂ =
      { toFun := fun U ↦
          (⟨U.toSubgroup.map (MonoidHom.fst G₁ G₂), (prodOrderIso G₁ G₂ U).1.isChermakDelgado⟩,
            ⟨U.toSubgroup.map (MonoidHom.snd G₁ G₂), (prodOrderIso G₁ G₂ U).2.isChermakDelgado⟩)
        invFun := fun p ↦
          ⟨p.1.toSubgroup.prod p.2.toSubgroup,
            Subgroup.isChermakDelgado_prod_mk_iff.mpr
              ⟨p.1.isChermakDelgado, p.2.isChermakDelgado⟩⟩
        left_inv := (prodOrderIso G₁ G₂).left_inv
        right_inv := (prodOrderIso G₁ G₂).right_inv
        map_rel_iff' := (prodOrderIso G₁ G₂).map_rel_iff' } := rfl

variable {G₁ G₂}

/-- The underlying subgroup of `(prodOrderIso G₁ G₂).symm (X, Y)` is `X.toSubgroup.prod
Y.toSubgroup`. -/
@[simp, grind =]
theorem toSubgroup_prodOrderIso_symm (X : ChermakDelgado G₁) (Y : ChermakDelgado G₂) :
    ((prodOrderIso G₁ G₂).symm (X, Y)).toSubgroup = X.toSubgroup.prod Y.toSubgroup := rfl

/-- The first coordinate of `prodOrderIso G₁ G₂ U` has underlying subgroup equal to the first
projection of `U.toSubgroup`. -/
@[simp, grind =]
theorem toSubgroup_prodOrderIso_fst (U : ChermakDelgado (G₁ × G₂)) :
    (prodOrderIso G₁ G₂ U).1.toSubgroup = U.toSubgroup.map (MonoidHom.fst G₁ G₂) := rfl

/-- The second coordinate of `prodOrderIso G₁ G₂ U` has underlying subgroup equal to the second
projection of `U.toSubgroup`. -/
@[simp, grind =]
theorem toSubgroup_prodOrderIso_snd (U : ChermakDelgado (G₁ × G₂)) :
    (prodOrderIso G₁ G₂ U).2.toSubgroup = U.toSubgroup.map (MonoidHom.snd G₁ G₂) := rfl

end DirectProductOrderIso

end ChermakDelgado

/-! ### 4. Height, Coheight, Maximal Chains, Atoms, and Coatoms on `ChermakDelgado G` -/

private lemma ltSeries_length_le_natCard {α : Type*} [Preorder α] [Finite α] (p : LTSeries α) :
    p.length ≤ Nat.card α := by
  have hle := Nat.card_le_card_of_injective p p.strictMono.injective
  rw [Nat.card_fin] at hle
  omega

private lemma intervalLength_eq_length_of_compositionSeries {α : Type*} [Lattice α]
    [IsModularLattice α] {a b : α} (s : CompositionSeries α) (hhead : s.head = a)
    (hlast : s.last = b) : Order.intervalLength a b = s.length := by
  let t : LTSeries α := s.map ⟨id, fun h ↦ h.lt⟩
  have hab : a ≤ b := hhead ▸ hlast ▸ t.head_le_last
  have : Fact (a ≤ b) := ⟨hab⟩
  have hmem (i : Fin (s.length + 1)) : s i ∈ Set.Icc a b :=
    ⟨hhead ▸ t.head_le i, hlast ▸ t.monotone (Fin.le_last i)⟩
  let s' : CompositionSeries (Set.Icc a b) :=
    { length := s.length
      toFun := fun i ↦ ⟨s i, hmem i⟩
      step := fun i ↦ ⟨(s.step i).1, fun z h1 h2 ↦ (s.step i).2 h1 h2⟩ }
  have hs'_head : s'.head = ⊥ := Subtype.ext hhead
  have hs'_last : s'.last = ⊤ := Subtype.ext hlast
  apply WithBot.coe_injective
  rw [Order.coe_intervalLength hab,
    ← ModularLattice.krullDim_compositionSeries s' hs'_head hs'_last]
  rfl

namespace ChermakDelgado

section HeightAndCoheight

variable {G : Type*} [Group G] [Finite G]

/-- Every element of `ChermakDelgado G` has finite height (`Order.height H < ⊤`). -/
theorem height_lt_top (H : ChermakDelgado G) : Order.height H < ⊤ :=
  lt_of_le_of_lt
    (Order.height_le fun p _ ↦ Nat.cast_le.mpr (ltSeries_length_le_natCard p))
    (ENat.natCast_lt_top _)

/-- Every element of `ChermakDelgado G` has finite coheight (`Order.coheight H < ⊤`). -/
theorem coheight_lt_top (H : ChermakDelgado G) : Order.coheight H < ⊤ :=
  lt_of_le_of_lt
    (Order.coheight_le fun p _ ↦ Nat.cast_le.mpr (ltSeries_length_le_natCard p))
    (ENat.natCast_lt_top _)

/-- The height of $H \in \mathcal{CD}(G)$ equals the modular interval length $\ell([\bot, H])$. -/
theorem height_eq_intervalLength (H : ChermakDelgado G) :
    Order.height H = Order.intervalLength ⊥ H :=
  (Order.intervalLength_bot_eq_height H).symm

/-- The coheight of $H \in \mathcal{CD}(G)$ equals the modular interval length $\ell([H, \top])$. -/
theorem coheight_eq_intervalLength (H : ChermakDelgado G) :
    Order.coheight H = Order.intervalLength H ⊤ := by
  apply WithBot.coe_injective
  rw [Order.coe_intervalLength le_top, Order.coheight_eq_krullDim_Ici]
  exact Order.krullDim_eq_of_orderIso
    { toFun := fun x ↦ ⟨x.val, x.property, le_top⟩
      invFun := fun x ↦ ⟨x.val, x.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

/-- **Height–coheight complementarity**: for every $H \in \mathcal{CD}(G)$,
$\mathrm{height}(H) + \mathrm{coheight}(H) = \mathrm{height}(\top)$. -/
theorem height_add_coheight (H : ChermakDelgado G) :
    Order.height H + Order.coheight H = Order.height (⊤ : ChermakDelgado G) := by
  rw [height_eq_intervalLength H, coheight_eq_intervalLength H, height_eq_intervalLength ⊤,
    ← Order.intervalLength_eq_add (bot_le : (⊥ : ChermakDelgado G) ≤ H) le_top]

/-- The height of $\top$ equals the coheight of $\bot$ in `ChermakDelgado G`. -/
theorem height_top_eq_coheight_bot :
    Order.height (⊤ : ChermakDelgado G) = Order.coheight (⊥ : ChermakDelgado G) := by
  simpa using (height_add_coheight (⊥ : ChermakDelgado G)).symm

/-- Any composition series in `ChermakDelgado G` from $\bot$ to $H$ has length equal to
`Order.height H`. -/
theorem height_eq_length_of_compositionSeries (H : ChermakDelgado G)
    (s : CompositionSeries (ChermakDelgado G)) (hbot : s.head = ⊥) (hlast : s.last = H) :
    Order.height H = s.length := by
  rw [height_eq_intervalLength H]
  exact intervalLength_eq_length_of_compositionSeries s hbot hlast

/-- Any composition series in `ChermakDelgado G` from $H$ to $\top$ has length equal to
`Order.coheight H`. -/
theorem coheight_eq_length_of_compositionSeries (H : ChermakDelgado G)
    (s : CompositionSeries (ChermakDelgado G)) (hhead : s.head = H) (htop : s.last = ⊤) :
    Order.coheight H = s.length := by
  rw [coheight_eq_intervalLength H]
  exact intervalLength_eq_length_of_compositionSeries s hhead htop

/-- Centralizer duality exchanges height and coheight:
$\mathrm{height}(C_G(H)) = \mathrm{coheight}(H)$. -/
theorem height_centralizer (H : ChermakDelgado G) :
    Order.height H.centralizer = Order.coheight H := by
  simpa [centralizerOrderIso_apply] using
    Order.height_orderIso (centralizerOrderIso G) (OrderDual.toDual H)

/-- Centralizer duality exchanges coheight and height:
$\mathrm{coheight}(C_G(H)) = \mathrm{height}(H)$. -/
theorem coheight_centralizer (H : ChermakDelgado G) :
    Order.coheight H.centralizer = Order.height H := by
  rw [← height_centralizer H.centralizer, centralizer_centralizer]

/-- An element of `ChermakDelgado G` is an atom iff its height equals $1$. -/
theorem isAtom_iff_height_eq_one (H : ChermakDelgado G) :
    IsAtom H ↔ Order.height H = 1 := by
  rw [show (1 : ℕ∞) = (0 : ℕ) + 1 by simp, Order.height_eq_coe_add_one_iff]
  simp only [height_lt_top H, true_and, Nat.cast_zero, Order.height_eq_zero, nonpos_iff_eq_zero,
    isMin_iff_eq_bot]
  exact ⟨fun ⟨hne, hlt⟩ ↦ ⟨⟨⊥, bot_lt_iff_ne_bot.mpr hne, rfl⟩, hlt⟩,
    fun ⟨⟨K, hKH, hK⟩, hlt⟩ ↦ ⟨(hK ▸ hKH).ne', hlt⟩⟩

/-- An element of `ChermakDelgado G` is a coatom iff its coheight equals $1$. -/
theorem isCoatom_iff_coheight_eq_one (H : ChermakDelgado G) :
    IsCoatom H ↔ Order.coheight H = 1 := by
  rw [show (1 : ℕ∞) = (0 : ℕ) + 1 by simp, Order.coheight_eq_coe_add_one_iff]
  simp only [coheight_lt_top H, true_and, Nat.cast_zero, Order.coheight_eq_zero, nonpos_iff_eq_zero,
    isMax_iff_eq_top]
  exact ⟨fun ⟨hne, hgt⟩ ↦ ⟨⟨⊤, lt_top_iff_ne_top.mpr hne, rfl⟩, hgt⟩,
    fun ⟨⟨K, hHK, hK⟩, hgt⟩ ↦ ⟨(hK ▸ hHK).ne, hgt⟩⟩

/-- Centralizer duality sends coatoms of `ChermakDelgado G` to atoms. -/
theorem isAtom_centralizer_iff_isCoatom (H : ChermakDelgado G) :
    IsAtom H.centralizer ↔ IsCoatom H := by
  rw [isAtom_iff_height_eq_one, height_centralizer, isCoatom_iff_coheight_eq_one]

/-- Centralizer duality sends atoms of `ChermakDelgado G` to coatoms. -/
theorem isCoatom_centralizer_iff_isAtom (H : ChermakDelgado G) :
    IsCoatom H.centralizer ↔ IsAtom H := by
  rw [isCoatom_iff_coheight_eq_one, coheight_centralizer, isAtom_iff_height_eq_one]

/-- Every covering step $H \lessdot K$ in `ChermakDelgado G` increases height by exactly $1$. -/
theorem height_eq_succ_of_covBy {H K : ChermakDelgado G} (h : H ⋖ K) :
    Order.height K = Order.height H + 1 := by
  let s : CompositionSeries (ChermakDelgado G) :=
    { length := 1
      toFun := fun i ↦ if i = 0 then H else K
      step := fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim i 0
        exact h }
  have hs_head : s.head = H := by simp [s, RelSeries.head]
  have hs_last : s.last = K := by simp [s, RelSeries.last]
  have hlen : Order.intervalLength H K = 1 := by
    simpa [s] using intervalLength_eq_length_of_compositionSeries s hs_head hs_last
  rw [height_eq_intervalLength K, height_eq_intervalLength H,
    Order.intervalLength_eq_add (bot_le : (⊥ : ChermakDelgado G) ≤ H) h.le, hlen]

/-- Every element of `ChermakDelgado G` of positive height $n + 1$ covers an element of height
$n$. -/
theorem exists_covBy_of_height_eq_succ {H : ChermakDelgado G} {n : ℕ}
    (h : Order.height H = (n + 1 : ℕ)) :
    ∃ H₀ : ChermakDelgado G, H₀ ⋖ H ∧ Order.height H₀ = n := by
  rw [Nat.cast_add, Nat.cast_one, Order.height_eq_coe_add_one_iff] at h
  obtain ⟨_, ⟨H₀, hH₀lt, hH₀⟩, hle⟩ := h
  refine ⟨H₀, ⟨hH₀lt, fun K hH₀K hKH ↦ ?_⟩, hH₀⟩
  have hlt : Order.height H₀ < Order.height K := Order.height_strictMono hH₀K (height_lt_top H₀)
  exact (not_le_of_gt (hH₀ ▸ hlt)) (hle K hKH)

/-- The Chermak–Delgado lattice has height $0$ iff $\bot = \top$. -/
theorem height_top_eq_zero_iff :
    Order.height (⊤ : ChermakDelgado G) = 0 ↔ (⊥ : ChermakDelgado G) = ⊤ := by
  rw [Order.height_eq_zero, isMin_iff_eq_bot, eq_comm]

/-- For every finite abelian group $G$, the Chermak–Delgado lattice has height $0$. -/
theorem height_top_eq_zero_of_isMulCommutative [IsMulCommutative G] :
    Order.height (⊤ : ChermakDelgado G) = 0 := by
  rw [height_top_eq_zero_iff]
  apply ChermakDelgado.ext
  have hbot := Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mp
    (⊥ : ChermakDelgado G).isChermakDelgado
  have htop := Subgroup.isChermakDelgado_iff_eq_top_of_isMulCommutative.mp
    (⊤ : ChermakDelgado G).isChermakDelgado
  rw [hbot, htop]

/-- If $\top \in \mathcal{CD}(G)$ and $\mathrm{height}(\mathcal{CD}(G)) = 0$, then $G$ is
abelian. -/
theorem isMulCommutative_of_top_isChermakDelgado_of_height_zero
    (hG : (⊤ : Subgroup G).IsChermakDelgado) (h0 : Order.height (⊤ : ChermakDelgado G) = 0) :
    IsMulCommutative G := by
  have hmin_eq_max : Group.chermakDelgadoMin G = Group.chermakDelgadoMax G :=
    congrArg toSubgroup (height_top_eq_zero_iff.mp h0)
  rw [Group.chermakDelgadoMin_eq_center_of_top hG,
    Group.chermakDelgadoMax_eq_top_iff.mpr hG] at hmin_eq_max
  exact Subgroup.center_eq_top_iff.mp hmin_eq_max

/-- The Chermak–Delgado lattice has height $1$ iff $\bot < \top$ and every element is $\bot$ or
$\top$. -/
theorem height_top_eq_one_iff :
    Order.height (⊤ : ChermakDelgado G) = 1 ↔
      (⊥ : ChermakDelgado G) < ⊤ ∧ ∀ H : ChermakDelgado G, H = ⊥ ∨ H = ⊤ := by
  rw [← isAtom_iff_height_eq_one]
  refine ⟨fun ⟨hne, hlt⟩ ↦ ⟨bot_lt_iff_ne_bot.mpr hne, fun H ↦ ?_⟩,
    fun ⟨hlt, hall⟩ ↦ ⟨hlt.ne', fun H hH ↦ (hall H).resolve_right hH.ne⟩⟩
  by_cases htop : H = ⊤
  · exact Or.inr htop
  · exact Or.inl (hlt H (lt_top_iff_ne_top.mpr htop))

/-- When `ChermakDelgado G` has height $2$, an element has height $1$ iff it lies strictly between
$\bot$ and $\top$. -/
theorem height_eq_one_iff_bot_lt_and_lt_top_of_height_two
    (h2 : Order.height (⊤ : ChermakDelgado G) = 2) (H : ChermakDelgado G) :
    Order.height H = 1 ↔ ⊥ < H ∧ H < ⊤ := by
  refine ⟨fun h1 ↦ ⟨bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_, lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩,
    fun ⟨hbot, htop⟩ ↦ ?_⟩
  · rw [hbot, Order.height_bot] at h1; exact zero_ne_one h1
  · rw [htop, h2] at h1; exact absurd h1 (by decide)
  · have hlt0 : (0 : ℕ∞) < Order.height H := by
      simpa using Order.height_strictMono hbot (height_lt_top (⊥ : ChermakDelgado G))
    have hlt2 : Order.height H < 2 := h2 ▸ Order.height_strictMono htop (height_lt_top H)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (height_lt_top H).ne
    rw [← hm] at hlt0 hlt2 ⊢
    have hm0 : 0 < m := by exact_mod_cast hlt0
    have hm2 : m < 2 := by exact_mod_cast hlt2
    have hm1 : m = 1 := by omega
    simp [hm1]

variable {G' : Type*} [Group G'] [Finite G']

/-- Group isomorphisms preserve the height of every Chermak–Delgado subgroup. -/
theorem height_orderIsoOfMulEquiv (e : G ≃* G') (H : ChermakDelgado G) :
    Order.height (orderIsoOfMulEquiv e H) = Order.height H :=
  Order.height_orderIso (orderIsoOfMulEquiv e) H

/-- Isomorphic finite groups have Chermak–Delgado lattices of the same height. -/
theorem height_top_congr (e : G ≃* G') :
    Order.height (⊤ : ChermakDelgado G) = Order.height (⊤ : ChermakDelgado G') := by
  rw [← (orderIsoOfMulEquiv e).map_top, height_orderIsoOfMulEquiv]

end HeightAndCoheight

end ChermakDelgado

/-! ### 5. Concrete Witnesses: $Q_8$ and $A_4$ -/

section ConcreteWitnesses

private abbrev Q8 := QuaternionGroup 2

private lemma q8_natCard : Nat.card Q8 = 8 := by simpa using QuaternionGroup.nat_card 2

private lemma q8_card_dvd (H : Subgroup Q8) : Nat.card H ∣ 8 :=
  q8_natCard ▸ Subgroup.card_subgroup_dvd_card H

private lemma q8_center_eq : Subgroup.center Q8 = Subgroup.zpowers (QuaternionGroup.a 2) :=
  QuaternionGroup.center_eq_zpowers_a (by decide)

private lemma q8_natCard_center : Nat.card ↥(Subgroup.center Q8) = 2 :=
  QuaternionGroup.natCard_center (by decide)

private lemma q8_orderOf_eq_four {g : Q8} (h4 : g ^ 4 = 1) (h1 : g ^ 1 ≠ 1) (h2 : g ^ 2 ≠ 1) :
    orderOf g = 4 := by
  have hdvd : orderOf g ∣ 4 := orderOf_dvd_of_pow_eq_one h4
  have hpos : 0 < orderOf g := orderOf_pos g
  have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases h : orderOf g
  · exact absurd (by simpa [h] using pow_orderOf_eq_one g) h1
  · exact absurd (by simpa [h] using pow_orderOf_eq_one g) h2
  · omega
  · rfl

private lemma q8_orderOf_a1 : orderOf (QuaternionGroup.a 1 : Q8) = 4 :=
  q8_orderOf_eq_four (by decide) (by decide) (by decide)

private lemma q8_orderOf_xa0 : orderOf (QuaternionGroup.xa 0 : Q8) = 4 :=
  q8_orderOf_eq_four (by decide) (by decide) (by decide)

private lemma q8_orderOf_xa1 : orderOf (QuaternionGroup.xa 1 : Q8) = 4 :=
  q8_orderOf_eq_four (by decide) (by decide) (by decide)

private lemma q8_card_zpowers_a1 : Nat.card ↥(Subgroup.zpowers (QuaternionGroup.a 1 : Q8)) = 4 :=
  (Nat.card_zpowers _).trans q8_orderOf_a1

private lemma q8_card_zpowers_xa0 : Nat.card ↥(Subgroup.zpowers (QuaternionGroup.xa 0 : Q8)) = 4 :=
  (Nat.card_zpowers _).trans q8_orderOf_xa0

private lemma q8_card_zpowers_xa1 : Nat.card ↥(Subgroup.zpowers (QuaternionGroup.xa 1 : Q8)) = 4 :=
  (Nat.card_zpowers _).trans q8_orderOf_xa1

private lemma q8_center_le_zpowers {g : Q8} (hsq : g ^ (2 : ℤ) = QuaternionGroup.a 2) :
    Subgroup.center Q8 ≤ Subgroup.zpowers g := by
  rw [q8_center_eq, Subgroup.zpowers_le]; exact ⟨2, hsq⟩

private lemma q8_zpowers_noncenter (g : Q8) (hg : g ∉ Subgroup.center Q8) :
    Subgroup.zpowers g = Subgroup.zpowers (QuaternionGroup.a 1 : Q8) ∨
      Subgroup.zpowers g = Subgroup.zpowers (QuaternionGroup.xa 0 : Q8) ∨
      Subgroup.zpowers g = Subgroup.zpowers (QuaternionGroup.xa 1 : Q8) := by
  have hc : ∀ i : ZMod (2 * 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rw [q8_center_eq] at hg
  cases g with
  | a i =>
    rcases hc i with rfl | rfl | rfl | rfl
    · exact absurd ⟨(0 : ℤ), by decide⟩ hg
    · exact Or.inl rfl
    · exact absurd (Subgroup.mem_zpowers _) hg
    · exact Or.inl (by rw [show (QuaternionGroup.a 3 : Q8) = (QuaternionGroup.a 1)⁻¹ by decide,
        Subgroup.zpowers_inv])
  | xa i =>
    rcases hc i with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (by
        rw [show (QuaternionGroup.xa 2 : Q8) = (QuaternionGroup.xa 0)⁻¹ by decide,
          Subgroup.zpowers_inv]))
    · exact Or.inr (Or.inr (by
        rw [show (QuaternionGroup.xa 3 : Q8) = (QuaternionGroup.xa 1)⁻¹ by decide,
          Subgroup.zpowers_inv]))

private lemma q8_subgroup_eq_of_card_four {H : Subgroup Q8} (hH : Nat.card H = 4) :
    H = Subgroup.zpowers (QuaternionGroup.a 1 : Q8) ∨
      H = Subgroup.zpowers (QuaternionGroup.xa 0 : Q8) ∨
      H = Subgroup.zpowers (QuaternionGroup.xa 1 : Q8) := by
  have hnotle : ¬ H ≤ Subgroup.center Q8 := fun hle ↦ by
    have hcard := Nat.card_le_card_of_injective (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
    rw [hH, q8_natCard_center] at hcard; omega
  obtain ⟨g, hgH, hgZ⟩ : ∃ g ∈ H, g ∉ Subgroup.center Q8 := by
    by_contra h; push Not at h; exact hnotle h
  have hzp_le : Subgroup.zpowers g ≤ H := Subgroup.zpowers_le.mpr hgH
  rcases q8_zpowers_noncenter g hgZ with h | h | h
  · exact Or.inl
      (eq_of_le_of_natCard_eq_subgroup (h ▸ hzp_le) (q8_card_zpowers_a1.trans hH.symm)).symm
  · exact Or.inr (Or.inl
      (eq_of_le_of_natCard_eq_subgroup (h ▸ hzp_le) (q8_card_zpowers_xa0.trans hH.symm)).symm)
  · exact Or.inr (Or.inr
      (eq_of_le_of_natCard_eq_subgroup (h ▸ hzp_le) (q8_card_zpowers_xa1.trans hH.symm)).symm)

private lemma q8_measure_of_card_four {H : Subgroup Q8} (hH : Nat.card H = 4) :
    H.chermakDelgadoMeasure = 16 ∧ Subgroup.center Q8 ≤ H := by
  have hcyc_and_Z : IsCyclic H ∧ Subgroup.center Q8 ≤ H := by
    rcases q8_subgroup_eq_of_card_four hH with rfl | rfl | rfl <;>
      exact ⟨inferInstance, q8_center_le_zpowers (by decide)⟩
  have hle_cent : H ≤ Subgroup.centralizer (H : Set Q8) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr hcyc_and_Z.1.isMulCommutative
  have hcent_ne_top : Subgroup.centralizer (H : Set Q8) ≠ ⊤ := fun htop ↦ by
    have hZ : H ≤ Subgroup.center Q8 := fun x hx ↦
      Subgroup.mem_center_iff.mpr fun y ↦
        (Subgroup.mem_centralizer_iff.mp (htop ▸ Subgroup.mem_top y) x hx).symm
    have hcard := Nat.card_le_card_of_injective (Subgroup.inclusion hZ)
      (Subgroup.inclusion_injective hZ)
    rw [hH, q8_natCard_center] at hcard; omega
  have hcent_ge : 4 ≤ Nat.card ↥(Subgroup.centralizer (H : Set Q8)) :=
    calc 4 = Nat.card H := hH.symm
      _ ≤ Nat.card ↥(Subgroup.centralizer (H : Set Q8)) :=
          Nat.card_le_card_of_injective (Subgroup.inclusion hle_cent)
            (Subgroup.inclusion_injective hle_cent)
  have hcent_lt : Nat.card ↥(Subgroup.centralizer (H : Set Q8)) < 8 := by
    have hlt := natCard_lt_of_lt_subgroup (lt_top_iff_ne_top.mpr hcent_ne_top)
    rwa [Subgroup.card_top, q8_natCard] at hlt
  have hcent_dvd := q8_card_dvd (Subgroup.centralizer (H : Set Q8))
  have hcent_eq : Nat.card ↥(Subgroup.centralizer (H : Set Q8)) = 4 := by
    interval_cases h : Nat.card ↥(Subgroup.centralizer (H : Set Q8)) <;> omega
  exact ⟨by rw [Subgroup.chermakDelgadoMeasure_def, hH, hcent_eq], hcyc_and_Z.2⟩

private lemma q8_measure_and_center (H : Subgroup Q8) :
    (Subgroup.center Q8 ≤ H ∧ H.chermakDelgadoMeasure = 16) ∨
      (¬ Subgroup.center Q8 ≤ H ∧ H.chermakDelgadoMeasure = 8) := by
  have hdvd : Nat.card H ∣ 8 := q8_card_dvd H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hle8 : Nat.card H ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  interval_cases hcard : Nat.card H
  · right
    have hbot : H = ⊥ :=
      (eq_of_le_of_natCard_eq_subgroup bot_le (by rw [Subgroup.card_bot, hcard])).symm
    subst hbot
    refine ⟨fun hle ↦ ?_, by rw [Subgroup.chermakDelgadoMeasure_bot, q8_natCard]⟩
    have h := Nat.card_le_card_of_injective (Subgroup.inclusion hle)
      (Subgroup.inclusion_injective hle)
    rw [q8_natCard_center, Subgroup.card_bot] at h; omega
  · left
    have hZ : H = Subgroup.center Q8 :=
      q8_center_eq.symm ▸ (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide)).mp hcard
    subst hZ
    have hcent : Subgroup.centralizer ((Subgroup.center Q8 : Subgroup Q8) : Set Q8) = ⊤ :=
      Subgroup.centralizer_eq_top_iff_subset.mpr le_rfl
    exact ⟨le_rfl, by rw [Subgroup.chermakDelgadoMeasure_def, hcent, Subgroup.card_top,
      q8_natCard_center, q8_natCard]⟩
  · omega
  · left; obtain ⟨hm, hZ⟩ := q8_measure_of_card_four hcard; exact ⟨hZ, hm⟩
  · omega
  · omega
  · omega
  · left
    have htop : H = ⊤ :=
      eq_of_le_of_natCard_eq_subgroup le_top (by rw [Subgroup.card_top, q8_natCard, hcard])
    subst htop
    exact ⟨le_top, by rw [Subgroup.chermakDelgadoMeasure_top, q8_natCard, q8_natCard_center]⟩

/-- The maximum Chermak–Delgado measure of the quaternion group $Q_8$ equals $16$. -/
theorem Group.maxChermakDelgadoMeasure_quaternionGroup_two :
    Group.maxChermakDelgadoMeasure (QuaternionGroup 2) = 16 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max (QuaternionGroup 2)
    rw [← hH]
    rcases q8_measure_and_center H with ⟨_, hm⟩ | ⟨_, hm⟩ <;> omega
  · have htop : (⊤ : Subgroup (QuaternionGroup 2)).chermakDelgadoMeasure = 16 := by
      rw [Subgroup.chermakDelgadoMeasure_top, q8_natCard, q8_natCard_center]
    exact htop ▸ Group.chermakDelgadoMeasure_le_max (⊤ : Subgroup (QuaternionGroup 2))

/-- A subgroup $H \le Q_8$ is Chermak–Delgado if and only if $Z(Q_8) \le H$. -/
theorem Subgroup.isChermakDelgado_quaternionGroup_two_iff {H : Subgroup (QuaternionGroup 2)} :
    H.IsChermakDelgado ↔ Subgroup.center (QuaternionGroup 2) ≤ H := by
  rw [Subgroup.isChermakDelgado_iff, Group.maxChermakDelgadoMeasure_quaternionGroup_two]
  rcases q8_measure_and_center H with ⟨hZ, hm⟩ | ⟨hZ, hm⟩
  · exact ⟨fun _ ↦ hZ, fun _ ↦ hm⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd h hZ⟩

/-- The Chermak–Delgado lattice of $Q_8$ has height $2$. -/
theorem ChermakDelgado.height_top_quaternionGroup_two :
    Order.height (⊤ : ChermakDelgado (QuaternionGroup 2)) = 2 := by
  have hZ_cd : (Subgroup.center Q8).IsChermakDelgado :=
    Subgroup.isChermakDelgado_quaternionGroup_two_iff.mpr le_rfl
  have hI_cd : (Subgroup.zpowers (QuaternionGroup.a 1 : Q8)).IsChermakDelgado :=
    Subgroup.isChermakDelgado_quaternionGroup_two_iff.mpr (q8_center_le_zpowers (by decide))
  have htop_cd : (⊤ : Subgroup Q8).IsChermakDelgado :=
    Subgroup.isChermakDelgado_quaternionGroup_two_iff.mpr le_top
  let b₀ : ChermakDelgado Q8 := ⟨Subgroup.center Q8, hZ_cd⟩
  let b₁ : ChermakDelgado Q8 := ⟨Subgroup.zpowers (QuaternionGroup.a 1 : Q8), hI_cd⟩
  let b₂ : ChermakDelgado Q8 := ⟨⊤, htop_cd⟩
  have hb₀_eq : b₀ = ⊥ := ChermakDelgado.ext
    (Group.chermakDelgadoMin_eq_center_of_top htop_cd).symm
  have hb₂_eq : b₂ = ⊤ := ChermakDelgado.ext
    (Group.chermakDelgadoMax_eq_top_iff.mpr htop_cd).symm
  have h01 : b₀ ⋖ b₁ := by
    refine ⟨ChermakDelgado.toSubgroup_lt.mp (lt_of_le_of_ne (q8_center_le_zpowers (by decide))
      fun heq ↦ by
        have hcard := congrArg (fun K : Subgroup Q8 ↦ Nat.card K) heq
        rw [q8_natCard_center, q8_card_zpowers_a1] at hcard; omega), fun K h0K hK1 ↦ ?_⟩
    have hlt1 := natCard_lt_of_lt_subgroup (ChermakDelgado.toSubgroup_lt.mpr h0K)
    have hlt2 := natCard_lt_of_lt_subgroup (ChermakDelgado.toSubgroup_lt.mpr hK1)
    rw [show b₀.toSubgroup = Subgroup.center Q8 from rfl, q8_natCard_center] at hlt1
    rw [show b₁.toSubgroup = Subgroup.zpowers (QuaternionGroup.a 1 : Q8) from rfl,
      q8_card_zpowers_a1] at hlt2
    have hdvd := q8_card_dvd K.toSubgroup
    have h3 : Nat.card K.toSubgroup = 3 := by omega
    rw [h3] at hdvd; omega
  have h12 : b₁ ⋖ b₂ := by
    refine ⟨ChermakDelgado.toSubgroup_lt.mp (lt_of_le_of_ne le_top fun heq ↦ by
      have hcard := congrArg (fun K : Subgroup Q8 ↦ Nat.card K) heq
      rw [q8_card_zpowers_a1, Subgroup.card_top, q8_natCard] at hcard; omega), fun K h1K hK2 ↦ ?_⟩
    have hlt1 := natCard_lt_of_lt_subgroup (ChermakDelgado.toSubgroup_lt.mpr h1K)
    have hlt2 := natCard_lt_of_lt_subgroup (ChermakDelgado.toSubgroup_lt.mpr hK2)
    rw [show b₁.toSubgroup = Subgroup.zpowers (QuaternionGroup.a 1 : Q8) from rfl,
      q8_card_zpowers_a1] at hlt1
    rw [show b₂.toSubgroup = (⊤ : Subgroup Q8) from rfl, Subgroup.card_top, q8_natCard] at hlt2
    have hdvd := q8_card_dvd K.toSubgroup
    interval_cases h : Nat.card K.toSubgroup <;> omega
  let s : CompositionSeries (ChermakDelgado Q8) :=
    { length := 2
      toFun := ![b₀, b₁, b₂]
      step := fun i ↦ by fin_cases i <;> assumption }
  simpa [s] using ChermakDelgado.height_eq_length_of_compositionSeries (⊤ : ChermakDelgado Q8) s
    hb₀_eq hb₂_eq

private lemma q8_notMem_zpowers_four {g x : Q8} (hord : orderOf g = 4)
    (h0 : g ^ (0 : ℤ) ≠ x) (h1 : g ^ (1 : ℤ) ≠ x) (h2 : g ^ (2 : ℤ) ≠ x) (h3 : g ^ (3 : ℤ) ≠ x) :
    x ∉ Subgroup.zpowers g := by
  rintro ⟨k, hk⟩
  dsimp only at hk
  rw [← zpow_mod_orderOf, hord, Nat.cast_ofNat] at hk
  have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hrem with h | h | h | h <;> rw [h] at hk
  exacts [h0 hk, h1 hk, h2 hk, h3 hk]

/-- The subgroup interval $[Z(Q_8), Q_8]$ (which coincides with $\mathcal{CD}(Q_8)$) has
cardinality $5$. -/
theorem Subgroup.natCard_Icc_center_top_quaternionGroup_two :
    Nat.card (Set.Icc (Subgroup.center (QuaternionGroup 2)) ⊤) = 5 := by
  let f : Fin 5 → Set.Icc (Subgroup.center Q8) ⊤
    | ⟨0, _⟩ => ⟨Subgroup.center Q8, le_rfl, le_top⟩
    | ⟨1, _⟩ => ⟨Subgroup.zpowers (QuaternionGroup.a 1 : Q8),
        q8_center_le_zpowers (by decide), le_top⟩
    | ⟨2, _⟩ => ⟨Subgroup.zpowers (QuaternionGroup.xa 0 : Q8),
        q8_center_le_zpowers (by decide), le_top⟩
    | ⟨3, _⟩ => ⟨Subgroup.zpowers (QuaternionGroup.xa 1 : Q8),
        q8_center_le_zpowers (by decide), le_top⟩
    | ⟨4, _⟩ => ⟨⊤, le_top, le_rfl⟩
  have hne_a1_xa0 : (QuaternionGroup.a 1 : Q8) ∉ Subgroup.zpowers (QuaternionGroup.xa 0 : Q8) :=
    q8_notMem_zpowers_four q8_orderOf_xa0 (by decide) (by decide) (by decide) (by decide)
  have hne_a1_xa1 : (QuaternionGroup.a 1 : Q8) ∉ Subgroup.zpowers (QuaternionGroup.xa 1 : Q8) :=
    q8_notMem_zpowers_four q8_orderOf_xa1 (by decide) (by decide) (by decide) (by decide)
  have hne_xa0_xa1 : (QuaternionGroup.xa 0 : Q8) ∉ Subgroup.zpowers (QuaternionGroup.xa 1 : Q8) :=
    q8_notMem_zpowers_four q8_orderOf_xa1 (by decide) (by decide) (by decide) (by decide)
  have hinj : Function.Injective f := by
    intro i j hij
    have hval : (f i).val = (f j).val := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | exfalso
    all_goals dsimp only [f] at hval
    all_goals try exact absurd (congrArg (fun K : Subgroup Q8 ↦ Nat.card K) hval) (by
      simp only [q8_natCard_center, q8_card_zpowers_a1, q8_card_zpowers_xa0, q8_card_zpowers_xa1,
        Subgroup.card_top, q8_natCard]; decide)
    · exact hne_a1_xa0 (hval ▸ Subgroup.mem_zpowers _)
    · exact hne_a1_xa1 (hval ▸ Subgroup.mem_zpowers _)
    · exact hne_a1_xa0 (hval.symm ▸ Subgroup.mem_zpowers _)
    · exact hne_xa0_xa1 (hval ▸ Subgroup.mem_zpowers _)
    · exact hne_a1_xa1 (hval.symm ▸ Subgroup.mem_zpowers _)
    · exact hne_xa0_xa1 (hval.symm ▸ Subgroup.mem_zpowers _)
  have hsurj : Function.Surjective f := by
    rintro ⟨H, hZH, _⟩
    have hdvd : Nat.card H ∣ 8 := q8_card_dvd H
    have hge2 : 2 ≤ Nat.card H :=
      calc 2 = Nat.card ↥(Subgroup.center Q8) := q8_natCard_center.symm
        _ ≤ Nat.card H :=
            Nat.card_le_card_of_injective (Subgroup.inclusion hZH)
              (Subgroup.inclusion_injective hZH)
    have hle8 : Nat.card H ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    interval_cases hcard : Nat.card H
    · exact ⟨⟨0, by decide⟩, Subtype.ext
        (eq_of_le_of_natCard_eq_subgroup hZH (q8_natCard_center.trans hcard.symm))⟩
    · omega
    · rcases q8_subgroup_eq_of_card_four hcard with h | h | h
      · exact ⟨⟨1, by decide⟩, Subtype.ext h.symm⟩
      · exact ⟨⟨2, by decide⟩, Subtype.ext h.symm⟩
      · exact ⟨⟨3, by decide⟩, Subtype.ext h.symm⟩
    · omega
    · omega
    · omega
    · exact ⟨⟨4, by decide⟩, Subtype.ext (eq_of_le_of_natCard_eq_subgroup le_top
        (by rw [Subgroup.card_top, q8_natCard, hcard])).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_fin]

/-- The alternating group $A_4$ does not belong to its own Chermak–Delgado lattice (its Klein
four-group achieves measure at least $16 > 12 = m_{A_4}(A_4)$). -/
theorem Subgroup.not_isChermakDelgado_top_alternatingGroup_fin_four :
    ¬ (⊤ : Subgroup (alternatingGroup (Fin 4))).IsChermakDelgado := by
  intro htop
  have hcard4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  have hA4_card : Nat.card (alternatingGroup (Fin 4)) = 12 :=
    alternatingGroup.card_of_card_eq_four hcard4
  have hA4_center : Subgroup.center (alternatingGroup (Fin 4)) = ⊥ :=
    alternatingGroup.center_eq_bot (by simp)
  have hm_top : (⊤ : Subgroup (alternatingGroup (Fin 4))).chermakDelgadoMeasure = 12 := by
    rw [Subgroup.chermakDelgadoMeasure_top, hA4_card, hA4_center, Subgroup.card_bot, mul_one]
  let V := alternatingGroup.kleinFour (Fin 4)
  have hV_kf : IsKleinFour V := alternatingGroup.kleinFour_isKleinFour hcard4
  have hV_comm : IsMulCommutative V := hV_kf.isMulCommutative
  have hV_le : V ≤ Subgroup.centralizer (V : Set (alternatingGroup (Fin 4))) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr hV_comm
  have hV_card : Nat.card V = 4 := hV_kf.card_four
  have hV_cent : 4 ≤ Nat.card ↥(Subgroup.centralizer (V : Set (alternatingGroup (Fin 4)))) :=
    calc 4 = Nat.card V := hV_card.symm
      _ ≤ Nat.card ↥(Subgroup.centralizer (V : Set (alternatingGroup (Fin 4)))) :=
          Nat.card_le_card_of_injective (Subgroup.inclusion hV_le)
            (Subgroup.inclusion_injective hV_le)
  have hm_V : 16 ≤ V.chermakDelgadoMeasure := by
    rw [Subgroup.chermakDelgadoMeasure_def, hV_card]
    exact Nat.mul_le_mul_left 4 hV_cent
  have hle := Group.chermakDelgadoMeasure_le_max V
  rw [← Subgroup.isChermakDelgado_iff.mp htop, hm_top] at hle
  omega

end ConcreteWitnesses
