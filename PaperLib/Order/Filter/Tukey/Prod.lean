module

public import PaperLib.Order.Filter.Tukey.Basic
public import Mathlib.Order.SupClosed

/-!
# Cofinal Substructures, Products, and Join-Semilattice Idempotence

This module establishes the invariance and preservation properties of relative and absolute Tukey
reducibility under mutual cofinality, passing to cofinal subtypes, subset-preserving order
isomorphisms, binary Cartesian products, arbitrary indexed products (`Pi`), and finite powers of
join-semilattices (`SemilatticeSup`).

## Main declarations

- `PaperLib.Order.IsCofinalFor.isRelativeTukeyQuotient_id`,
  `PaperLib.Order.IsCofinalFor.relTukeyGe`, `PaperLib.Order.relTukeyEquiv_of_isCofinalFor`:
  mutual cofinality invariance of relative Tukey dominance and equivalence.
- `PaperLib.Order.IsCofinal.isTukeyQuotient_subtypeVal`,
  `PaperLib.Order.IsCofinal.tukeyEquiv_subtype`: Tukey equivalence between any cofinal subset
  $C \subseteq P$ (with the induced preorder) and $P$.
- `PaperLib.Order.OrderIso.isRelativeTukeyQuotient_of_mapsTo`,
  `PaperLib.Order.OrderIso.relTukeyEquiv_of_image_eq`: relative Tukey quotients and equivalences
  induced by order isomorphisms.
- `PaperLib.Order.IsRelativeTukeyQuotient.prodMap`, `PaperLib.Order.IsTukeyQuotient.prodMap`,
  `PaperLib.Order.IsRelativeTukeyMap.prodMap`, `PaperLib.Order.IsTukeyMap.prodMap`,
  `PaperLib.Order.IsRelativeGaloisTukeyConnection.prodMap`,
  `PaperLib.Order.IsGaloisTukeyConnection.prodMap`, `PaperLib.Order.RelTukeyGe.prodMap`,
  `PaperLib.Order.TukeyGe.prod`, `PaperLib.Order.RelTukeyEquiv.prodCongr`,
  `PaperLib.Order.TukeyEquiv.prodCongr`: binary product preservation of Tukey quotients, Tukey
  maps, Galois–Tukey connections, dominance, and equivalence.
- `PaperLib.Order.RelTukeyGe.fst_of_nonempty`, `PaperLib.Order.RelTukeyGe.snd_of_nonempty`,
  `PaperLib.Order.TukeyGe.fst`, `PaperLib.Order.TukeyGe.snd`,
  `PaperLib.Order.relTukeyEquiv_prodComm`, `PaperLib.Order.tukeyEquiv_prodComm`,
  `PaperLib.Order.relTukeyEquiv_prodAssoc`, `PaperLib.Order.tukeyEquiv_prodAssoc`: projections,
  commutativity, and associativity of binary products up to Tukey equivalence.
- `PaperLib.Order.IsRelativeTukeyQuotient.piMap`, `PaperLib.Order.IsTukeyQuotient.piMap`,
  `PaperLib.Order.RelTukeyGe.piMap`, `PaperLib.Order.TukeyGe.pi`,
  `PaperLib.Order.RelTukeyEquiv.piCongr`, `PaperLib.Order.TukeyEquiv.piCongr`: preservation of
  Tukey quotients, dominance, and equivalence under arbitrary indexed products.
- `PaperLib.Order.relTukeyEquiv_prod_self_of_supClosed`, `PaperLib.Order.tukeyEquiv_prod_self`,
  `PaperLib.Order.relTukeyEquiv_pi_const_of_supClosed`,
  `PaperLib.Order.tukeyEquiv_fun_of_finite`: join-semilattice idempotence $P \times P \equiv_T P$
  and $P^\iota \equiv_T P$ for nonempty finite index types.

## Source correspondence

-
  `PaperLib.Order.IsCofinalFor.isRelativeTukeyQuotient_id`,
  `PaperLib.Order.IsCofinalFor.relTukeyGe`, `PaperLib.Order.relTukeyEquiv_of_isCofinalFor`,
  `PaperLib.Order.IsCofinal.isTukeyQuotient_subtypeVal`,
  `PaperLib.Order.IsCofinal.tukeyEquiv_subtype`,
  `PaperLib.Order.OrderIso.isRelativeTukeyQuotient_of_mapsTo`,
  `PaperLib.Order.OrderIso.relTukeyEquiv_of_image_eq`.
-
  `PaperLib.Order.IsRelativeTukeyQuotient.prodMap`, `PaperLib.Order.IsTukeyQuotient.prodMap`,
  `PaperLib.Order.IsRelativeTukeyMap.prodMap`, `PaperLib.Order.IsTukeyMap.prodMap`,
  `PaperLib.Order.IsRelativeGaloisTukeyConnection.prodMap`,
  `PaperLib.Order.IsGaloisTukeyConnection.prodMap`, `PaperLib.Order.RelTukeyGe.prodMap`,
  `PaperLib.Order.TukeyGe.prod`, `PaperLib.Order.RelTukeyEquiv.prodCongr`,
  `PaperLib.Order.TukeyEquiv.prodCongr`,
  `PaperLib.Order.isRelativeTukeyQuotient_fst_of_nonempty`,
  `PaperLib.Order.isRelativeTukeyQuotient_snd_of_nonempty`, `PaperLib.Order.isTukeyQuotient_fst`,
  `PaperLib.Order.isTukeyQuotient_snd`, `PaperLib.Order.RelTukeyGe.fst_of_nonempty`,
  `PaperLib.Order.RelTukeyGe.snd_of_nonempty`, `PaperLib.Order.TukeyGe.fst`,
  `PaperLib.Order.TukeyGe.snd`, `PaperLib.Order.relTukeyEquiv_prodComm`,
  `PaperLib.Order.tukeyEquiv_prodComm`, `PaperLib.Order.relTukeyEquiv_prodAssoc`,
  `PaperLib.Order.tukeyEquiv_prodAssoc`, `PaperLib.Order.IsRelativeTukeyQuotient.piMap`,
  `PaperLib.Order.IsTukeyQuotient.piMap`, `PaperLib.Order.RelTukeyGe.piMap`,
  `PaperLib.Order.TukeyGe.pi`, `PaperLib.Order.RelTukeyEquiv.piCongr`,
  `PaperLib.Order.TukeyEquiv.piCongr`,
  `PaperLib.Order.isRelativeTukeyQuotient_diag_of_supClosed`,
  `PaperLib.Order.relTukeyEquiv_prod_self_of_supClosed`, `PaperLib.Order.tukeyEquiv_prod_self`,
  `PaperLib.Order.relTukeyEquiv_pi_const_of_supClosed`,
  `PaperLib.Order.tukeyEquiv_fun_of_finite`.

## References

* Xuan Gong, Dekui Peng, *Cofinal types of topological groups*, arXiv:2605.25445 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

section CofinalAndOrderIso

/-- If $P_2'$ is cofinal for $P_1'$ in a preorder $P$, then the identity map on $P$ is a relative
Tukey quotient from $(P_2', P)$ to $(P_1', P)$. -/
theorem IsCofinalFor.isRelativeTukeyQuotient_id {P : Type*} [Preorder P]
    {P₁' P₂' : Set P} (h : IsCofinalFor P₁' P₂') :
    IsRelativeTukeyQuotient P₂' P₁' id := by
  rw [isRelativeTukeyQuotient_iff]
  intro C hC
  rw [Set.image_id]
  exact h.trans hC

/-- If $P_2'$ is cofinal for $P_1'$ in a preorder $P$, then $(P_2', P) \ge_T (P_1', P)$. -/
theorem IsCofinalFor.relTukeyGe {P : Type*} [Preorder P] {P₁' P₂' : Set P}
    (h : IsCofinalFor P₁' P₂') :
    RelTukeyGe P₂' P₁' :=
  relTukeyGe_iff.mpr ⟨id, IsCofinalFor.isRelativeTukeyQuotient_id h⟩

/-- Mutually cofinal subsets $P_1', P_2' \subseteq P$ define relatively Tukey equivalent pairs
$(P_1', P) \equiv_T (P_2', P)$. -/
theorem relTukeyEquiv_of_isCofinalFor {P : Type*} [Preorder P] {P₁' P₂' : Set P}
    (h₁₂ : IsCofinalFor P₁' P₂') (h₂₁ : IsCofinalFor P₂' P₁') :
    RelTukeyEquiv P₁' P₂' :=
  relTukeyEquiv_iff.mpr ⟨IsCofinalFor.relTukeyGe h₂₁, IsCofinalFor.relTukeyGe h₁₂⟩

/-- The subtype inclusion `Subtype.val : C → P` of a cofinal subset $C \subseteq P$ is an absolute
Tukey quotient. -/
theorem IsCofinal.isTukeyQuotient_subtypeVal {P : Type*} [Preorder P] {C : Set P}
    (hC : IsCofinal C) :
    IsTukeyQuotient (Subtype.val : C → P) := by
  rw [isTukeyQuotient_iff_forall_exists_le]
  intro p
  rcases hC p with ⟨c₀, hc₀, hpc₀⟩
  exact ⟨⟨c₀, hc₀⟩, fun c hc ↦ hpc₀.trans hc⟩

/-- Every cofinal subset $C \subseteq P$ endowed with the induced preorder is Tukey equivalent to
$P$ ($C \equiv_T P$). -/
theorem IsCofinal.tukeyEquiv_subtype {P : Type*} [Preorder P] {C : Set P}
    (hC : IsCofinal C) :
    TukeyEquiv C P := by
  rw [tukeyEquiv_iff_tukeyGe]
  refine ⟨tukeyGe_iff_exists_isTukeyQuotient.mpr
    ⟨Subtype.val, IsCofinal.isTukeyQuotient_subtypeVal hC⟩, ?_⟩
  rw [tukeyGe_iff_exists_forall_exists_le]
  refine ⟨fun p ↦ ⟨(hC p).choose, (hC p).choose_spec.1⟩, fun c₀ ↦ ?_⟩
  exact ⟨c₀.val, fun p hp ↦ hp.trans (hC p).choose_spec.2⟩

/-- An order isomorphism $e : P \simeq_o Q$ whose inverse maps $Q'$ into $P'$ is a relative Tukey
quotient from $(P', P)$ to $(Q', Q)$. -/
theorem OrderIso.isRelativeTukeyQuotient_of_mapsTo {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) {P' : Set P} {Q' : Set Q} (h : Set.MapsTo e.symm Q' P') :
    IsRelativeTukeyQuotient P' Q' e := by
  rw [isRelativeTukeyQuotient_iff_forall_exists_le]
  exact fun q' hq' ↦ ⟨e.symm q', h hq', fun p hp ↦ (e.symm_apply_le).mp hp⟩

/-- An order isomorphism $e : P \simeq_o Q$ mapping $P'$ onto $Q'$ ($e '' P' = Q'$) induces a
relative Tukey equivalence $(P', P) \equiv_T (Q', Q)$. -/
theorem OrderIso.relTukeyEquiv_of_image_eq {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) {P' : Set P} {Q' : Set Q} (h : e '' P' = Q') :
    RelTukeyEquiv P' Q' := by
  have hsymm : Set.MapsTo e.symm Q' P' := by
    subst h
    rintro _ ⟨p', hp', rfl⟩
    rw [e.symm_apply_apply]
    exact hp'
  have hfwd : Set.MapsTo e P' Q' := h ▸ Set.mapsTo_image e P'
  exact relTukeyEquiv_iff.mpr
    ⟨relTukeyGe_iff.mpr ⟨e, OrderIso.isRelativeTukeyQuotient_of_mapsTo e hsymm⟩,
     relTukeyGe_iff.mpr ⟨e.symm, OrderIso.isRelativeTukeyQuotient_of_mapsTo e.symm hfwd⟩⟩

end CofinalAndOrderIso

section BinaryProdMaps

variable {P₁ P₂ Q₁ Q₂ : Type*} [Preorder P₁] [Preorder P₂] [Preorder Q₁] [Preorder Q₂]

/-- Binary product of relative Tukey quotients: if $\varphi_1 : P_1 \to Q_1$ and
$\varphi_2 : P_2 \to Q_2$ are relative Tukey quotients on $(P_1', Q_1')$ and $(P_2', Q_2')$, then
`Prod.map φ₁ φ₂` is a relative Tukey quotient from $(P_1' \times P_2',\, P_1 \times P_2)$ to
$(Q_1' \times Q_2',\, Q_1 \times Q_2)$. -/
theorem IsRelativeTukeyQuotient.prodMap
    {P₁' : Set P₁} {Q₁' : Set Q₁} {P₂' : Set P₂} {Q₂' : Set Q₂}
    {φ₁ : P₁ → Q₁} {φ₂ : P₂ → Q₂}
    (h₁ : IsRelativeTukeyQuotient P₁' Q₁' φ₁) (h₂ : IsRelativeTukeyQuotient P₂' Q₂' φ₂) :
    IsRelativeTukeyQuotient (P₁' ×ˢ P₂') (Q₁' ×ˢ Q₂') (Prod.map φ₁ φ₂) := by
  rw [isRelativeTukeyQuotient_iff_forall_exists_le] at h₁ h₂ ⊢
  rintro ⟨q₁', q₂'⟩ ⟨hq₁', hq₂'⟩
  rcases h₁ q₁' hq₁' with ⟨p₁', hp₁', hle₁⟩
  rcases h₂ q₂' hq₂' with ⟨p₂', hp₂', hle₂⟩
  exact ⟨(p₁', p₂'), ⟨hp₁', hp₂'⟩, fun ⟨p₁, p₂⟩ ⟨hp₁, hp₂⟩ ↦ ⟨hle₁ p₁ hp₁, hle₂ p₂ hp₂⟩⟩

/-- Binary product of absolute Tukey quotients: if $\varphi_1 : P_1 \to Q_1$ and
$\varphi_2 : P_2 \to Q_2$ are Tukey quotients, then `Prod.map φ₁ φ₂` is a Tukey quotient. -/
theorem IsTukeyQuotient.prodMap {φ₁ : P₁ → Q₁} {φ₂ : P₂ → Q₂}
    (h₁ : IsTukeyQuotient φ₁) (h₂ : IsTukeyQuotient φ₂) :
    IsTukeyQuotient (Prod.map φ₁ φ₂) := by
  rw [isTukeyQuotient_iff_isRelativeTukeyQuotient_univ] at h₁ h₂ ⊢
  simpa only [Set.univ_prod_univ] using h₁.prodMap h₂

/-- Binary product of relative Tukey maps: if $\psi_1 : Q_1 \to P_1$ and $\psi_2 : Q_2 \to P_2$ are
relative Tukey maps from $(Q_k', Q_k)$ to $(P_k', P_k)$ for $k \in \{1, 2\}$, then `Prod.map ψ₁ ψ₂`
is a relative Tukey map from $(Q_1' \times Q_2',\, Q_1 \times Q_2)$ to
$(P_1' \times P_2',\, P_1 \times P_2)$. -/
theorem IsRelativeTukeyMap.prodMap
    {P₁' : Set P₁} {Q₁' : Set Q₁} {P₂' : Set P₂} {Q₂' : Set Q₂}
    {ψ₁ : Q₁ → P₁} {ψ₂ : Q₂ → P₂}
    (h₁ : IsRelativeTukeyMap P₁' Q₁' ψ₁) (h₂ : IsRelativeTukeyMap P₂' Q₂' ψ₂) :
    IsRelativeTukeyMap (P₁' ×ˢ P₂') (Q₁' ×ˢ Q₂') (Prod.map ψ₁ ψ₂) := by
  rw [isRelativeTukeyMap_iff] at h₁ h₂ ⊢
  refine ⟨fun ⟨q₁', q₂'⟩ ⟨hq₁', hq₂'⟩ ↦ ⟨h₁.1 q₁' hq₁', h₂.1 q₂' hq₂'⟩,
    fun D hD ⟨⟨u₁, u₂⟩, hu⟩ ↦ ?_⟩
  have hD₁ : Prod.fst '' D ⊆ Q₁' := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hD hx).1
  have hD₂ : Prod.snd '' D ⊆ Q₂' := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hD hx).2
  have hbdd₁ : BddAbove (ψ₁ '' (Prod.fst '' D)) := by
    refine ⟨u₁, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hu ⟨x, hx, rfl⟩).1
  have hbdd₂ : BddAbove (ψ₂ '' (Prod.snd '' D)) := by
    refine ⟨u₂, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (hu ⟨x, hx, rfl⟩).2
  rcases h₁.2 (Prod.fst '' D) hD₁ hbdd₁ with ⟨v₁, hv₁⟩
  rcases h₂.2 (Prod.snd '' D) hD₂ hbdd₂ with ⟨v₂, hv₂⟩
  exact ⟨(v₁, v₂), fun x hx ↦ ⟨hv₁ ⟨x, hx, rfl⟩, hv₂ ⟨x, hx, rfl⟩⟩⟩

/-- Binary product of absolute Tukey maps: if $\psi_1 : Q_1 \to P_1$ and $\psi_2 : Q_2 \to P_2$ are
Tukey maps, then `Prod.map ψ₁ ψ₂` is a Tukey map. -/
theorem IsTukeyMap.prodMap {ψ₁ : Q₁ → P₁} {ψ₂ : Q₂ → P₂}
    (h₁ : IsTukeyMap ψ₁) (h₂ : IsTukeyMap ψ₂) :
    IsTukeyMap (Prod.map ψ₁ ψ₂) := by
  rw [isTukeyMap_iff_isRelativeTukeyMap_univ] at h₁ h₂ ⊢
  simpa only [Set.univ_prod_univ] using h₁.prodMap h₂

/-- Binary product of relative Galois–Tukey connections: if $(\psi_1, \varphi_1)$ and
$(\psi_2, \varphi_2)$ are relative Galois–Tukey connections, then
$(\psi_1 \times \psi_2,\, \varphi_1 \times \varphi_2)$ is a relative Galois–Tukey connection
between $(P_1' \times P_2',\, P_1 \times P_2)$ and $(Q_1' \times Q_2',\, Q_1 \times Q_2)$. -/
theorem IsRelativeGaloisTukeyConnection.prodMap
    {P₁' : Set P₁} {Q₁' : Set Q₁} {P₂' : Set P₂} {Q₂' : Set Q₂}
    {ψ₁ : Q₁ → P₁} {φ₁ : P₁ → Q₁} {ψ₂ : Q₂ → P₂} {φ₂ : P₂ → Q₂}
    (h₁ : IsRelativeGaloisTukeyConnection P₁' Q₁' ψ₁ φ₁)
    (h₂ : IsRelativeGaloisTukeyConnection P₂' Q₂' ψ₂ φ₂) :
    IsRelativeGaloisTukeyConnection (P₁' ×ˢ P₂') (Q₁' ×ˢ Q₂')
      (Prod.map ψ₁ ψ₂) (Prod.map φ₁ φ₂) := by
  rw [isRelativeGaloisTukeyConnection_iff] at h₁ h₂ ⊢
  exact ⟨fun ⟨q₁', q₂'⟩ ⟨hq₁', hq₂'⟩ ↦ ⟨h₁.1 q₁' hq₁', h₂.1 q₂' hq₂'⟩,
    fun ⟨q₁', q₂'⟩ ⟨hq₁', hq₂'⟩ ⟨p₁, p₂⟩ ⟨hle₁, hle₂⟩ ↦
      ⟨h₁.2 q₁' hq₁' p₁ hle₁, h₂.2 q₂' hq₂' p₂ hle₂⟩⟩

/-- Binary product of absolute Galois–Tukey connections: if $(\psi_1, \varphi_1)$ and
$(\psi_2, \varphi_2)$ are Galois–Tukey connections, then
$(\psi_1 \times \psi_2,\, \varphi_1 \times \varphi_2)$ is a Galois–Tukey connection. -/
theorem IsGaloisTukeyConnection.prodMap
    {ψ₁ : Q₁ → P₁} {φ₁ : P₁ → Q₁} {ψ₂ : Q₂ → P₂} {φ₂ : P₂ → Q₂}
    (h₁ : IsGaloisTukeyConnection ψ₁ φ₁) (h₂ : IsGaloisTukeyConnection ψ₂ φ₂) :
    IsGaloisTukeyConnection (Prod.map ψ₁ ψ₂) (Prod.map φ₁ φ₂) := by
  rw [isGaloisTukeyConnection_iff] at h₁ h₂ ⊢
  exact fun ⟨q₁, q₂⟩ ⟨p₁, p₂⟩ ⟨hle₁, hle₂⟩ ↦ ⟨h₁ q₁ p₁ hle₁, h₂ q₂ p₂ hle₂⟩

/-- Binary Cartesian products preserve relative Tukey dominance `RelTukeyGe`. -/
theorem RelTukeyGe.prodMap
    {P₁' : Set P₁} {Q₁' : Set Q₁} {P₂' : Set P₂} {Q₂' : Set Q₂}
    (h₁ : RelTukeyGe P₁' Q₁') (h₂ : RelTukeyGe P₂' Q₂') :
    RelTukeyGe (P₁' ×ˢ P₂') (Q₁' ×ˢ Q₂') := by
  rcases relTukeyGe_iff.mp h₁ with ⟨φ₁, hφ₁⟩
  rcases relTukeyGe_iff.mp h₂ with ⟨φ₂, hφ₂⟩
  exact relTukeyGe_iff.mpr ⟨Prod.map φ₁ φ₂, hφ₁.prodMap hφ₂⟩

/-- Binary Cartesian products preserve absolute Tukey dominance `TukeyGe`. -/
theorem TukeyGe.prod (h₁ : TukeyGe P₁ Q₁) (h₂ : TukeyGe P₂ Q₂) :
    TukeyGe (P₁ × P₂) (Q₁ × Q₂) := by
  rw [tukeyGe_iff] at h₁ h₂ ⊢
  simpa only [Set.univ_prod_univ] using h₁.prodMap h₂

/-- Binary Cartesian products preserve relative Tukey equivalence `RelTukeyEquiv`. -/
theorem RelTukeyEquiv.prodCongr
    {P₁' : Set P₁} {Q₁' : Set Q₁} {P₂' : Set P₂} {Q₂' : Set Q₂}
    (h₁ : RelTukeyEquiv P₁' Q₁') (h₂ : RelTukeyEquiv P₂' Q₂') :
    RelTukeyEquiv (P₁' ×ˢ P₂') (Q₁' ×ˢ Q₂') := by
  rcases relTukeyEquiv_iff.mp h₁ with ⟨h₁₂, h₂₁⟩
  rcases relTukeyEquiv_iff.mp h₂ with ⟨h₁₂', h₂₁'⟩
  exact relTukeyEquiv_iff.mpr ⟨h₁₂.prodMap h₁₂', h₂₁.prodMap h₂₁'⟩

/-- Binary Cartesian products preserve absolute Tukey equivalence `TukeyEquiv`. -/
theorem TukeyEquiv.prodCongr (h₁ : TukeyEquiv P₁ Q₁) (h₂ : TukeyEquiv P₂ Q₂) :
    TukeyEquiv (P₁ × P₂) (Q₁ × Q₂) := by
  rcases tukeyEquiv_iff_tukeyGe.mp h₁ with ⟨h₁₂, h₂₁⟩
  rcases tukeyEquiv_iff_tukeyGe.mp h₂ with ⟨h₁₂', h₂₁'⟩
  exact tukeyEquiv_iff_tukeyGe.mpr ⟨h₁₂.prod h₁₂', h₂₁.prod h₂₁'⟩

end BinaryProdMaps

section BinaryProdProjectionsAndSymmetry

/-- When $Q' \subseteq Q$ is nonempty, the first projection `Prod.fst : P × Q → P` is a relative
Tukey quotient from $(P' \times Q',\, P \times Q)$ to $(P', P)$. -/
theorem isRelativeTukeyQuotient_fst_of_nonempty {P Q : Type*} [Preorder P] [Preorder Q]
    {P' : Set P} {Q' : Set Q} (hQ' : Q'.Nonempty) :
    IsRelativeTukeyQuotient (P' ×ˢ Q') P' Prod.fst := by
  rcases hQ' with ⟨q₀, hq₀⟩
  rw [isRelativeTukeyQuotient_iff_forall_exists_le]
  exact fun p' hp' ↦ ⟨(p', q₀), ⟨hp', hq₀⟩, fun _ hp ↦ hp.1⟩

/-- When $P' \subseteq P$ is nonempty, the second projection `Prod.snd : P × Q → Q` is a relative
Tukey quotient from $(P' \times Q',\, P \times Q)$ to $(Q', Q)$. -/
theorem isRelativeTukeyQuotient_snd_of_nonempty {P Q : Type*} [Preorder P] [Preorder Q]
    {P' : Set P} {Q' : Set Q} (hP' : P'.Nonempty) :
    IsRelativeTukeyQuotient (P' ×ˢ Q') Q' Prod.snd := by
  rcases hP' with ⟨p₀, hp₀⟩
  rw [isRelativeTukeyQuotient_iff_forall_exists_le]
  exact fun q' hq' ↦ ⟨(p₀, q'), ⟨hp₀, hq'⟩, fun _ hp ↦ hp.2⟩

/-- When $Q$ is nonempty, the first projection `Prod.fst : P × Q → P` is an absolute Tukey
quotient. -/
theorem isTukeyQuotient_fst (P Q : Type*) [Preorder P] [Preorder Q] [Nonempty Q] :
    IsTukeyQuotient (Prod.fst : P × Q → P) := by
  rw [isTukeyQuotient_iff_isRelativeTukeyQuotient_univ, ← Set.univ_prod_univ]
  exact isRelativeTukeyQuotient_fst_of_nonempty Set.univ_nonempty

/-- When $P$ is nonempty, the second projection `Prod.snd : P × Q → Q` is an absolute Tukey
quotient. -/
theorem isTukeyQuotient_snd (P Q : Type*) [Preorder P] [Preorder Q] [Nonempty P] :
    IsTukeyQuotient (Prod.snd : P × Q → Q) := by
  rw [isTukeyQuotient_iff_isRelativeTukeyQuotient_univ, ← Set.univ_prod_univ]
  exact isRelativeTukeyQuotient_snd_of_nonempty Set.univ_nonempty

/-- When $Q' \subseteq Q$ is nonempty, $(P' \times Q',\, P \times Q) \ge_T (P', P)$. -/
theorem RelTukeyGe.fst_of_nonempty {P Q : Type*} [Preorder P] [Preorder Q]
    {P' : Set P} {Q' : Set Q} (hQ' : Q'.Nonempty) :
    RelTukeyGe (P' ×ˢ Q') P' :=
  relTukeyGe_iff.mpr ⟨Prod.fst, isRelativeTukeyQuotient_fst_of_nonempty hQ'⟩

/-- When $P' \subseteq P$ is nonempty, $(P' \times Q',\, P \times Q) \ge_T (Q', Q)$. -/
theorem RelTukeyGe.snd_of_nonempty {P Q : Type*} [Preorder P] [Preorder Q]
    {P' : Set P} {Q' : Set Q} (hP' : P'.Nonempty) :
    RelTukeyGe (P' ×ˢ Q') Q' :=
  relTukeyGe_iff.mpr ⟨Prod.snd, isRelativeTukeyQuotient_snd_of_nonempty hP'⟩

/-- When $Q$ is nonempty, $P \times Q \ge_T P$. -/
theorem TukeyGe.fst (P Q : Type*) [Preorder P] [Preorder Q] [Nonempty Q] :
    TukeyGe (P × Q) P :=
  tukeyGe_iff_exists_isTukeyQuotient.mpr ⟨Prod.fst, isTukeyQuotient_fst P Q⟩

/-- When $P$ is nonempty, $P \times Q \ge_T Q$. -/
theorem TukeyGe.snd (P Q : Type*) [Preorder P] [Preorder Q] [Nonempty P] :
    TukeyGe (P × Q) Q :=
  tukeyGe_iff_exists_isTukeyQuotient.mpr ⟨Prod.snd, isTukeyQuotient_snd P Q⟩

/-- Commutativity of binary Cartesian products up to relative Tukey equivalence:
$(P' \times Q',\, P \times Q) \equiv_T (Q' \times P',\, Q \times P)$. -/
theorem relTukeyEquiv_prodComm {P Q : Type*} [Preorder P] [Preorder Q]
    (P' : Set P) (Q' : Set Q) :
    RelTukeyEquiv (P' ×ˢ Q') (Q' ×ˢ P') := by
  refine OrderIso.relTukeyEquiv_of_image_eq (OrderIso.prodComm : P × Q ≃o Q × P) ?_
  ext ⟨q, p⟩
  simp [and_comm]

/-- Commutativity of binary Cartesian products up to absolute Tukey equivalence:
$P \times Q \equiv_T Q \times P$. -/
theorem tukeyEquiv_prodComm (P Q : Type*) [Preorder P] [Preorder Q] :
    TukeyEquiv (P × Q) (Q × P) :=
  OrderIso.tukeyEquiv (OrderIso.prodComm : P × Q ≃o Q × P)

/-- Associativity of binary Cartesian products up to relative Tukey equivalence:
$((P' \times Q') \times R',\, (P \times Q) \times R) \equiv_T
(P' \times (Q' \times R'),\, P \times (Q \times R))$. -/
theorem relTukeyEquiv_prodAssoc {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]
    (P' : Set P) (Q' : Set Q) (R' : Set R) :
    RelTukeyEquiv ((P' ×ˢ Q') ×ˢ R') (P' ×ˢ (Q' ×ˢ R')) := by
  refine OrderIso.relTukeyEquiv_of_image_eq (OrderIso.prodAssoc P Q R) ?_
  ext ⟨p, q, r⟩
  simp [and_assoc]

/-- Associativity of binary Cartesian products up to absolute Tukey equivalence:
$(P \times Q) \times R \equiv_T P \times (Q \times R)$. -/
theorem tukeyEquiv_prodAssoc (P Q R : Type*) [Preorder P] [Preorder Q] [Preorder R] :
    TukeyEquiv ((P × Q) × R) (P × (Q × R)) :=
  OrderIso.tukeyEquiv (OrderIso.prodAssoc P Q R)

end BinaryProdProjectionsAndSymmetry

section PiProd

variable {ι : Type*} {P Q : ι → Type*} [∀ i, Preorder (P i)] [∀ i, Preorder (Q i)]

/-- Coordinatewise indexed product of relative Tukey quotients: if $\varphi_i : P_i \to Q_i$ is a
relative Tukey quotient from $(P_i', P_i)$ to $(Q_i', Q_i)$ for every $i : \iota$, then
`Pi.map φ` is a relative Tukey quotient from $(\prod_i P_i',\, \prod_i P_i)$ to
$(\prod_i Q_i',\, \prod_i Q_i)$. -/
theorem IsRelativeTukeyQuotient.piMap
    {P' : ∀ i, Set (P i)} {Q' : ∀ i, Set (Q i)} {φ : ∀ i, P i → Q i}
    (hφ : ∀ i, IsRelativeTukeyQuotient (P' i) (Q' i) (φ i)) :
    IsRelativeTukeyQuotient (Set.univ.pi P') (Set.univ.pi Q') (Pi.map φ) := by
  rw [isRelativeTukeyQuotient_iff_forall_exists_le]
  intro g' hg'
  have h : ∀ i, ∃ p' ∈ P' i, ∀ p : P i, p' ≤ p → g' i ≤ φ i p := fun i ↦
    (isRelativeTukeyQuotient_iff_forall_exists_le.mp (hφ i)) (g' i) (hg' i (Set.mem_univ i))
  exact ⟨fun i ↦ (h i).choose, Set.mem_univ_pi.mpr fun i ↦ (h i).choose_spec.1,
    fun f hf i ↦ (h i).choose_spec.2 (f i) (hf i)⟩

/-- Coordinatewise indexed product of absolute Tukey quotients: if $\varphi_i : P_i \to Q_i$ is a
Tukey quotient for every $i : \iota$, then `Pi.map φ` is a Tukey quotient on dependent functions. -/
theorem IsTukeyQuotient.piMap {φ : ∀ i, P i → Q i}
    (hφ : ∀ i, IsTukeyQuotient (φ i)) :
    IsTukeyQuotient (Pi.map φ) := by
  rw [isTukeyQuotient_iff_isRelativeTukeyQuotient_univ]
  have hφ' : ∀ i, IsRelativeTukeyQuotient (Set.univ : Set (P i)) (Set.univ : Set (Q i)) (φ i) :=
    fun i ↦ isTukeyQuotient_iff_isRelativeTukeyQuotient_univ.mp (hφ i)
  simpa only [Set.pi_univ] using IsRelativeTukeyQuotient.piMap hφ'

/-- Arbitrary indexed products preserve relative Tukey dominance `RelTukeyGe`. -/
theorem RelTukeyGe.piMap {P' : ∀ i, Set (P i)} {Q' : ∀ i, Set (Q i)}
    (h : ∀ i, RelTukeyGe (P' i) (Q' i)) :
    RelTukeyGe (Set.univ.pi P') (Set.univ.pi Q') := by
  have h' : ∀ i, ∃ φ : P i → Q i, IsRelativeTukeyQuotient (P' i) (Q' i) φ :=
    fun i ↦ relTukeyGe_iff.mp (h i)
  exact relTukeyGe_iff.mpr
    ⟨Pi.map (fun i ↦ (h' i).choose), IsRelativeTukeyQuotient.piMap fun i ↦ (h' i).choose_spec⟩

/-- Arbitrary indexed products preserve absolute Tukey dominance `TukeyGe`. -/
theorem TukeyGe.pi (h : ∀ i, TukeyGe (P i) (Q i)) :
    TukeyGe (∀ i, P i) (∀ i, Q i) := by
  have h' : ∀ i, RelTukeyGe (Set.univ : Set (P i)) (Set.univ : Set (Q i)) :=
    fun i ↦ tukeyGe_iff.mp (h i)
  rw [tukeyGe_iff]
  simpa only [Set.pi_univ] using RelTukeyGe.piMap h'

/-- Arbitrary indexed products preserve relative Tukey equivalence `RelTukeyEquiv`. -/
theorem RelTukeyEquiv.piCongr {P' : ∀ i, Set (P i)} {Q' : ∀ i, Set (Q i)}
    (h : ∀ i, RelTukeyEquiv (P' i) (Q' i)) :
    RelTukeyEquiv (Set.univ.pi P') (Set.univ.pi Q') :=
  relTukeyEquiv_iff.mpr
    ⟨RelTukeyGe.piMap fun i ↦ (relTukeyEquiv_iff.mp (h i)).1,
     RelTukeyGe.piMap fun i ↦ (relTukeyEquiv_iff.mp (h i)).2⟩

/-- Arbitrary indexed products preserve absolute Tukey equivalence `TukeyEquiv`. -/
theorem TukeyEquiv.piCongr (h : ∀ i, TukeyEquiv (P i) (Q i)) :
    TukeyEquiv (∀ i, P i) (∀ i, Q i) :=
  tukeyEquiv_iff_tukeyGe.mpr
    ⟨TukeyGe.pi fun i ↦ (tukeyEquiv_iff_tukeyGe.mp (h i)).1,
     TukeyGe.pi fun i ↦ (tukeyEquiv_iff_tukeyGe.mp (h i)).2⟩

end PiProd

section SemilatticeSup

/-- In a join-semilattice $P$, if $P' \subseteq P$ is closed under binary suprema (`SupClosed P'`),
then the diagonal map $p \mapsto (p, p)$ is a relative Tukey quotient from $(P', P)$ to
$(P' \times P',\, P \times P)$. -/
theorem isRelativeTukeyQuotient_diag_of_supClosed {P : Type*} [SemilatticeSup P] {P' : Set P}
    (hP' : SupClosed P') :
    IsRelativeTukeyQuotient P' (P' ×ˢ P') (fun p ↦ (p, p)) := by
  rw [isRelativeTukeyQuotient_iff_forall_exists_le]
  rintro ⟨p₁', p₂'⟩ ⟨hp₁', hp₂'⟩
  exact ⟨p₁' ⊔ p₂', hP' hp₁' hp₂', fun p hp ↦ ⟨le_sup_left.trans hp, le_sup_right.trans hp⟩⟩

/-- Join-semilattice idempotence for sup-closed relative pairs: if $P$ is a join-semilattice and
$P' \subseteq P$ satisfies `SupClosed P'`, then $(P' \times P',\, P \times P) \equiv_T (P', P)$. -/
theorem relTukeyEquiv_prod_self_of_supClosed {P : Type*} [SemilatticeSup P] {P' : Set P}
    (hP' : SupClosed P') :
    RelTukeyEquiv (P' ×ˢ P') P' := by
  refine relTukeyEquiv_iff.mpr ⟨?_, relTukeyGe_iff.mpr
    ⟨fun p ↦ (p, p), isRelativeTukeyQuotient_diag_of_supClosed hP'⟩⟩
  rw [relTukeyGe_iff_exists_forall_exists_le]
  exact ⟨Prod.fst, fun p' hp' ↦ ⟨(p', p'), ⟨hp', hp'⟩, fun _ hp ↦ hp.1⟩⟩

/-- Join-semilattice idempotence: every join-semilattice $P$ satisfies $P \times P \equiv_T P$. -/
theorem tukeyEquiv_prod_self (P : Type*) [SemilatticeSup P] :
    TukeyEquiv (P × P) P := by
  rw [tukeyEquiv_iff, ← Set.univ_prod_univ]
  exact relTukeyEquiv_prod_self_of_supClosed supClosed_univ

/-- Finite-power idempotence for sup-closed relative pairs in a join-semilattice: for any nonempty
finite index type $\iota$ and any sup-closed subset $P' \subseteq P$,
$((P')^\iota, P^\iota) \equiv_T (P', P)$. -/
theorem relTukeyEquiv_pi_const_of_supClosed {ι P : Type*} [SemilatticeSup P] [Finite ι]
    [Nonempty ι] {P' : Set P} (hP' : SupClosed P') :
    RelTukeyEquiv (Set.univ.pi fun _ : ι ↦ P') P' := by
  rcases ‹Nonempty ι› with ⟨i₀⟩
  have hfin : (Set.univ : Set ι).Finite := Set.finite_univ
  have hne : hfin.toFinset.Nonempty := ⟨i₀, hfin.mem_toFinset.mpr (Set.mem_univ i₀)⟩
  refine relTukeyEquiv_iff.mpr ⟨?_, ?_⟩
  · rw [relTukeyGe_iff_exists_forall_exists_le]
    exact ⟨fun f ↦ f i₀,
      fun p' hp' ↦ ⟨fun _ ↦ p', Set.mem_univ_pi.mpr fun _ ↦ hp', fun f hf ↦ hf i₀⟩⟩
  · rw [relTukeyGe_iff_exists_forall_exists_le]
    refine ⟨fun p _ ↦ p, fun g' hg' ↦ ?_⟩
    refine ⟨hfin.toFinset.sup' hne g',
      hP'.finsetSup'_mem hne (fun i hi ↦ hg' i (hfin.mem_toFinset.mp hi)), fun p hp i ↦ ?_⟩
    exact (Finset.le_sup' g' (hfin.mem_toFinset.mpr (Set.mem_univ i))).trans hp

/-- Finite-power idempotence for join-semilattices: for any nonempty finite index type $\iota$ and
any join-semilattice $P$, the coordinatewise function poset $\iota \to P$ satisfies
$(\iota \to P) \equiv_T P$. -/
theorem tukeyEquiv_fun_of_finite (ι P : Type*) [SemilatticeSup P] [Finite ι] [Nonempty ι] :
    TukeyEquiv (ι → P) P := by
  rw [tukeyEquiv_iff]
  simpa only [Set.pi_univ] using relTukeyEquiv_pi_const_of_supClosed (ι := ι) supClosed_univ

end SemilatticeSup

section NontrivialWitnesses

/-- Non-vacuity witness on a nontrivial carrier: the cofinal subset of even natural numbers is
Tukey equivalent to `ℕ`. -/
theorem tukeyEquiv_even_nat : TukeyEquiv {n : ℕ | Even n} ℕ := by
  refine IsCofinal.tukeyEquiv_subtype fun n ↦ ⟨2 * n, ⟨n, by omega⟩, by omega⟩

/-- Non-vacuity witness on a nontrivial carrier: the proper sup-closed subset of positive natural
numbers satisfies relative product idempotence in `ℕ`. -/
theorem relTukeyEquiv_prod_self_pos_nat :
    RelTukeyEquiv ({n : ℕ | 0 < n} ×ˢ {n : ℕ | 0 < n}) {n : ℕ | 0 < n} :=
  relTukeyEquiv_prod_self_of_supClosed (IsUpperSet.Ioi (0 : ℕ)).supClosed

end NontrivialWitnesses

end PaperLib.Order
