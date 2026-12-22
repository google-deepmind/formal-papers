module

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.Subgroup.CentralProduct
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Amalgamated Semidirect Products and Internal Central Products

This module develops internal and external amalgamated semidirect products, internal central
products, and the comparison with `Group.CentralProduct` when the action is trivial.

Given subgroups $H, K, M \le G$, $G$ is the *internal amalgamated semidirect product* of $H$ and $K$
over $M$ (`Subgroup.IsInternalAmalgamatedSemidirect H K M`) when $H \trianglelefteq G$,
$H \sqcup K = \top$, and $H \sqcap K = M$. This yields Noether's second isomorphism
$K / (M \cap K) \simeq^* G / H$, the unconditional cardinality law $|G| |M| = |H| |K|$, and
$p$-group closure; when $H$ and $K$ commute elementwise, this specializes to
`Subgroup.IsInternalCentralProductOver H K M`.

Externally, given $\psi : K \to^* \mathrm{MulAut}\ H$ and $\theta : M \to^* K$ ($M \le H$), we
construct the anti-diagonal subgroup $\Delta_{\psi,\theta} = \{\langle m, \theta(m)^{-1}\rangle
\mid m \in M\}$ (`Subgroup.amalgamatedSemidirectDiag`), prove normality under invariance and
compatibility (`Subgroup.normal_amalgamatedSemidirectDiag`), and define
`Group.AmalgamatedSemidirect ψ θ` as $(H \rtimes_\psi K) / \langle\!\langle \Delta_{\psi,\theta}
\rangle\!\rangle$, which coincides with $(H \rtimes_\psi K) / \Delta_{\psi,\theta}$ under the
compatibility laws. We prove the factor API, universal property `lift`, `internalMulEquiv`,
`centralProductMulEquiv`, and concrete witnesses on `DihedralGroup 4` and `Multiplicative (ZMod 4)`.

## Main declarations

- `Subgroup.IsInternalAmalgamatedSemidirect`, `Subgroup.IsInternalCentralProductOver`,
  `Subgroup.isInternalCentralProductOver_iff_isCentralProduct`,
  `Subgroup.IsCentralProduct.isInternalCentralProductOver`: internal amalgamated semidirect
  and central product predicates, `quotientInfMulEquiv`, `natCard_mul_natCard`, `isPGroup`, and
  `inf_le_center`.
- `Subgroup.amalgamatedSemidirectDiag`, `Subgroup.normal_amalgamatedSemidirectDiag`,
  `Subgroup.amalgamatedSemidirectRel`, `Subgroup.amalgamatedSemidirectRel_eq_diag`: anti-diagonal
  subgroup and normality.
- `Group.AmalgamatedSemidirect`, `Group.AmalgamatedSemidirect.mkHom`, `inl`, `inr`, `lift`,
  `internalMulEquiv`, `centralProductMulEquiv`, `isCentralProduct_inl_inr_one`,
  `isInternalCentralProductOver_one`: external amalgamated semidirect product API.
- `DihedralGroup.isInternalAmalgamatedSemidirect_four`,
  `DihedralGroup.not_isInternalCentralProductOver_four`,
  `Group.AmalgamatedSemidirect.zmod4Group`,
  `Group.AmalgamatedSemidirect.not_isMulCommutative_zmod4Group`,
  `Group.AmalgamatedSemidirect.not_inl_injective_zmod4_trivTheta`: concrete witnesses.

## References

* Rahul Dattatraya Kitture, Manoj K. Yadav, *Note on Caranti's Method of Construction of Miller
  groups*, arXiv:1607.02247 (2016) (source licensed under CC0 1.0).
-/

public section

section InternalAmalgamated

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G']

/-- A group $G$ is the *internal amalgamated semidirect product* of subgroups $H$ and $K$ over $M$
if $H$ is normal in $G$, $H \sqcup K = \top$, and $H \sqcap K = M$. -/
@[expose] def IsInternalAmalgamatedSemidirect (H K M : Subgroup G) : Prop :=
  H.Normal ∧ H ⊔ K = ⊤ ∧ H ⊓ K = M

/-- Definitional unfolding of `Subgroup.IsInternalAmalgamatedSemidirect`. -/
theorem isInternalAmalgamatedSemidirect_def (H K M : Subgroup G) :
    IsInternalAmalgamatedSemidirect H K M = (H.Normal ∧ H ⊔ K = ⊤ ∧ H ⊓ K = M) := rfl

/-- Characterization of `Subgroup.IsInternalAmalgamatedSemidirect`. -/
@[simp, grind =]
theorem isInternalAmalgamatedSemidirect_iff {H K M : Subgroup G} :
    IsInternalAmalgamatedSemidirect H K M ↔ H.Normal ∧ H ⊔ K = ⊤ ∧ H ⊓ K = M := Iff.rfl

namespace IsInternalAmalgamatedSemidirect

variable {H K M : Subgroup G}

/-- In an internal amalgamated semidirect product $G = H \rtimes_M K$, $H$ is normal in $G$. -/
theorem normal_left (h : IsInternalAmalgamatedSemidirect H K M) : H.Normal := h.1

/-- In an internal amalgamated semidirect product $G = H \rtimes_M K$, $H \sqcup K = \top$. -/
theorem sup_eq_top (h : IsInternalAmalgamatedSemidirect H K M) : H ⊔ K = ⊤ := h.2.1

/-- In an internal amalgamated semidirect product $G = H \rtimes_M K$, $H \sqcap K = M$. -/
theorem inf_eq (h : IsInternalAmalgamatedSemidirect H K M) : H ⊓ K = M := h.2.2

/-- The amalgamated subgroup $M$ is contained in $H$. -/
theorem le_left (h : IsInternalAmalgamatedSemidirect H K M) : M ≤ H :=
  h.inf_eq ▸ _root_.inf_le_left

/-- The amalgamated subgroup $M$ is contained in $K$. -/
theorem le_right (h : IsInternalAmalgamatedSemidirect H K M) : M ≤ K :=
  h.inf_eq ▸ _root_.inf_le_right

/-- Inside $K$, `M.subgroupOf K` equals `H.subgroupOf K`. -/
theorem subgroupOf_right_eq (h : IsInternalAmalgamatedSemidirect H K M) :
    M.subgroupOf K = H.subgroupOf K := by
  ext ⟨k, hk⟩; simp [Subgroup.mem_subgroupOf, ← h.inf_eq]

/-- The amalgamated subgroup $M$ is normal inside $K$. -/
theorem normal_subgroupOf_right (h : IsInternalAmalgamatedSemidirect H K M) :
    (M.subgroupOf K).Normal := by
  have := h.normal_left; rw [h.subgroupOf_right_eq]; infer_instance

/-- Every $g \in G$ factors as $x y$ with $x \in H$ and $y \in K$. -/
theorem exists_mul_eq (h : IsInternalAmalgamatedSemidirect H K M) (g : G) :
    ∃ x ∈ H, ∃ y ∈ K, g = x * y := by
  have := h.normal_left
  have hg : g ∈ (↑(H ⊔ K) : Set G) := h.sup_eq_top ▸ Set.mem_univ g
  rw [Subgroup.normal_mul] at hg
  rcases hg with ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, hx, y, hy, rfl⟩

/-- Second isomorphism theorem for internal amalgamated semidirect products: $K / M \simeq^* G / H$.
-/
noncomputable def quotientInfMulEquiv (h : IsInternalAmalgamatedSemidirect H K M) :
    let _ := h.normal_left
    let _ := h.normal_subgroupOf_right
    K ⧸ M.subgroupOf K ≃* G ⧸ H :=
  let _ := h.normal_left
  let _ := h.normal_subgroupOf_right
  let φ : K →* G ⧸ H := (QuotientGroup.mk' H).comp K.subtype
  have hsurj : Function.Surjective φ := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx, y, hy, rfl⟩ := h.exists_mul_eq g
    refine ⟨⟨y, hy⟩, ?_⟩
    change QuotientGroup.mk (y : G) = QuotientGroup.mk (x * y)
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff x).mpr hx, one_mul]
  have hker : M.subgroupOf K = φ.ker := by
    ext ⟨k, hk⟩; simp [φ, Subgroup.mem_subgroupOf, QuotientGroup.eq_one_iff, ← h.inf_eq]
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Evaluation of `quotientInfMulEquiv` on the coset of $k \in K$. -/
theorem quotientInfMulEquiv_mk (h : IsInternalAmalgamatedSemidirect H K M) (k : K) :
    let _ := h.normal_left
    let _ := h.normal_subgroupOf_right
    h.quotientInfMulEquiv (QuotientGroup.mk k) = QuotientGroup.mk (k : G) := by rfl

/-- Definitional characterization of `quotientInfMulEquiv` on cosets. -/
theorem quotientInfMulEquiv_def (h : IsInternalAmalgamatedSemidirect H K M) (k : K) :
    let _ := h.normal_left
    let _ := h.normal_subgroupOf_right
    h.quotientInfMulEquiv (QuotientGroup.mk k) = QuotientGroup.mk (k : G) := by rfl

/-- Unconditional cardinality law $|G| |M| = |H| |K|$ for an internal amalgamated semidirect
product. -/
theorem natCard_mul_natCard (h : IsInternalAmalgamatedSemidirect H K M) :
    Nat.card G * Nat.card M = Nat.card H * Nat.card K := by
  have := h.normal_left; have := h.normal_subgroupOf_right
  have hcardQ : Nat.card (G ⧸ H) = Nat.card (K ⧸ M.subgroupOf K) :=
    (Nat.card_congr h.quotientInfMulEquiv.toEquiv).symm
  have hcardM : Nat.card M = Nat.card (M.subgroupOf K) :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe h.le_right).toEquiv).symm
  rw [H.card_eq_card_quotient_mul_card_subgroup, hcardQ, hcardM, mul_right_comm,
    mul_comm _ (Nat.card H), ← (M.subgroupOf K).card_eq_card_quotient_mul_card_subgroup]

/-- Closure under $p$-groups: if $H$ and $K$ are $p$-groups in an internal amalgamated semidirect
product, then so is $G$. -/
theorem isPGroup (h : IsInternalAmalgamatedSemidirect H K M) {p : ℕ}
    (hH : IsPGroup p H) (hK : IsPGroup p K) : IsPGroup p G := by
  have := h.normal_left
  have hsup : IsPGroup p (H ⊔ K : Subgroup G) := IsPGroup.to_sup_of_normal_left hH hK
  rw [h.sup_eq_top] at hsup; exact hsup.of_equiv Subgroup.topEquiv

/-- Transport of `Subgroup.IsInternalAmalgamatedSemidirect` along $e : G \simeq^* G'$. -/
theorem map_mulEquiv (h : IsInternalAmalgamatedSemidirect H K M) (e : G ≃* G') :
    IsInternalAmalgamatedSemidirect
      (H.map e.toMonoidHom) (K.map e.toMonoidHom) (M.map e.toMonoidHom) := by
  refine ⟨h.normal_left.map e.toMonoidHom e.surjective, ?_, ?_⟩
  · rw [← Subgroup.map_sup, h.sup_eq_top, Subgroup.map_top_of_surjective _ e.surjective]
  · rw [← Subgroup.map_inf_eq H K e.toMonoidHom e.injective, h.inf_eq]

/-- Conjugation action $K \to^* \mathrm{MulAut}\ H$ induced by $H \trianglelefteq G$ in an internal
amalgamated semidirect product. -/
def conjAutHom (h : IsInternalAmalgamatedSemidirect H K M) : K →* MulAut H where
  toFun k :=
    { toFun := fun x ↦ ⟨(k : G) * (x : G) *
        (k : G)⁻¹, h.normal_left.conj_mem x.val x.property k.val⟩
      invFun := fun x ↦ ⟨(k : G)⁻¹ * (x : G) * (k : G), by
        simpa [mul_assoc] using h.normal_left.conj_mem x.val x.property (k : G)⁻¹⟩
      left_inv := fun _ ↦ by ext; group
      right_inv := fun _ ↦ by ext; group
      map_mul' := fun _ _ ↦ by ext; simp [mul_assoc] }
  map_one' := by ext; simp
  map_mul' := fun _ _ ↦ by ext; simp [mul_assoc]

/-- Definitional unfolding of `Subgroup.IsInternalAmalgamatedSemidirect.conjAutHom`. -/
theorem conjAutHom_def (h : IsInternalAmalgamatedSemidirect H K M) (k : K) (x : H) :
    h.conjAutHom k x =
        ⟨(k : G) * (x : G) * (k : G)⁻¹, h.normal_left.conj_mem x.val x.property k.val⟩ := by
  rfl

/-- Coercion to $G$ of `conjAutHom` applied to $k \in K$ and $x \in H$. -/
@[simp, grind =]
theorem coe_conjAutHom_apply (h : IsInternalAmalgamatedSemidirect H K M) (k : K) (x : H) :
    (h.conjAutHom k x : G) = (k : G) * (x : G) * (k : G)⁻¹ := by rfl

/-- Canonical inclusion homomorphism $M \cap H \to^* K$ in an internal amalgamated semidirect
product. -/
@[expose] def rightInclusion (h : IsInternalAmalgamatedSemidirect H K M) : M.subgroupOf H →* K where
  toFun m := ⟨(m.val : G), h.le_right m.property⟩
  map_one' := rfl
  map_mul' := fun _ _ ↦ rfl

/-- Definitional unfolding of `Subgroup.IsInternalAmalgamatedSemidirect.rightInclusion`. -/
theorem rightInclusion_def (h : IsInternalAmalgamatedSemidirect H K M) :
    ⇑h.rightInclusion = fun m ↦ ⟨(m.val : G), h.le_right m.property⟩ := by rfl

/-- Coercion to $G$ of `rightInclusion` applied to $m \in M \cap H$. -/
@[simp, grind =]
theorem coe_rightInclusion_apply (h : IsInternalAmalgamatedSemidirect H K M)
    (m : M.subgroupOf H) : (h.rightInclusion m : G) = (m.val : G) := by rfl

/-- `Subgroup.IsInternalAmalgamatedSemidirect.rightInclusion` is injective. -/
theorem rightInclusion_injective (h : IsInternalAmalgamatedSemidirect H K M) :
    Function.Injective h.rightInclusion :=
  fun _ _ heq ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : K → G) heq))

end IsInternalAmalgamatedSemidirect

/-- A group $G$ is the *internal central product* of subgroups $H$ and $K$ over $M$ if $H$ and $K$
form an internal central product (`H.IsCentralProduct K`) and $H \sqcap K = M$. -/
@[expose] def IsInternalCentralProductOver (H K M : Subgroup G) : Prop :=
  H.IsCentralProduct K ∧ H ⊓ K = M

/-- Bridge equivalence between `Subgroup.IsInternalCentralProductOver` and
`Subgroup.IsCentralProduct`. -/
theorem isInternalCentralProductOver_iff_isCentralProduct {H K M : Subgroup G} :
    IsInternalCentralProductOver H K M ↔ H.IsCentralProduct K ∧ H ⊓ K = M := Iff.rfl

/-- Characterization of `Subgroup.IsInternalCentralProductOver`. -/
@[simp, grind =]
theorem isInternalCentralProductOver_iff {H K M : Subgroup G} :
    IsInternalCentralProductOver H K M ↔
      (∀ h ∈ H, ∀ k ∈ K, Commute h k) ∧ H ⊔ K = ⊤ ∧ H ⊓ K = M := by
  rw [isInternalCentralProductOver_iff_isCentralProduct,
    isCentralProduct_iff_sup_eq_top_and_commute]
  exact ⟨fun ⟨⟨hsup, hcomm⟩, hinf⟩ ↦ ⟨hcomm, hsup, hinf⟩,
    fun ⟨hcomm, hsup, hinf⟩ ↦ ⟨⟨hsup, hcomm⟩, hinf⟩⟩

/-- Definitional unfolding of `Subgroup.IsInternalCentralProductOver`. -/
theorem isInternalCentralProductOver_def (H K M : Subgroup G) :
    IsInternalCentralProductOver H K M =
      ((∀ h ∈ H, ∀ k ∈ K, Commute h k) ∧ H ⊔ K = ⊤ ∧ H ⊓ K = M) :=
  propext isInternalCentralProductOver_iff

/-- Every `Subgroup.IsCentralProduct` gives an `IsInternalCentralProductOver` over $H \sqcap K$. -/
theorem IsCentralProduct.isInternalCentralProductOver {H K : Subgroup G}
    (h : H.IsCentralProduct K) : IsInternalCentralProductOver H K (H ⊓ K) :=
  ⟨h, rfl⟩

namespace IsInternalCentralProductOver

variable {H K M : Subgroup G}

/-- Underlying `Subgroup.IsCentralProduct` of an `IsInternalCentralProductOver`. -/
theorem isCentralProduct (h : IsInternalCentralProductOver H K M) : H.IsCentralProduct K := h.1

/-- Elements of $H$ and $K$ commute in an internal central product. -/
theorem commute (h : IsInternalCentralProductOver H K M) {x y : G} (hx : x ∈ H) (hy : y ∈ K) :
    Commute x y := h.isCentralProduct.commute hx hy

/-- In an internal central product, $H \sqcup K = \top$. -/
theorem sup_eq_top (h : IsInternalCentralProductOver H K M) : H ⊔ K = ⊤ :=
  h.isCentralProduct.sup_eq_top

/-- In an internal central product, $H \sqcap K = M$. -/
theorem inf_eq (h : IsInternalCentralProductOver H K M) : H ⊓ K = M := h.2

/-- The amalgamated subgroup $M$ is contained in $H$. -/
theorem le_left (h : IsInternalCentralProductOver H K M) : M ≤ H :=
  h.inf_eq ▸ _root_.inf_le_left

/-- The amalgamated subgroup $M$ is contained in $K$. -/
theorem le_right (h : IsInternalCentralProductOver H K M) : M ≤ K :=
  h.inf_eq ▸ _root_.inf_le_right

/-- Symmetry of `Subgroup.IsInternalCentralProductOver`. -/
theorem symm (h : IsInternalCentralProductOver H K M) : IsInternalCentralProductOver K H M :=
  ⟨h.isCentralProduct.symm, inf_comm K H ▸ h.inf_eq⟩

/-- In an internal central product $G = H \circ_M K$, $H$ is normal in $G$. -/
theorem normal_left (h : IsInternalCentralProductOver H K M) : H.Normal :=
  h.isCentralProduct.normal_left

/-- In an internal central product $G = H \circ_M K$, $K$ is normal in $G$. -/
theorem normal_right (h : IsInternalCentralProductOver H K M) : K.Normal :=
  h.isCentralProduct.normal_right

/-- In an internal central product $G = H \circ_M K$, the amalgamated subgroup $M$ is central. -/
theorem inf_le_center (h : IsInternalCentralProductOver H K M) : M ≤ Subgroup.center G :=
  h.inf_eq ▸ h.isCentralProduct.inf_le_center

/-- Every internal central product is an internal amalgamated semidirect product. -/
theorem isInternalAmalgamatedSemidirect (h : IsInternalCentralProductOver H K M) :
    IsInternalAmalgamatedSemidirect H K M := ⟨h.normal_left, h.sup_eq_top, h.inf_eq⟩

/-- Cardinality identity $|G| |M| = |H| |K|$ for an internal central product. -/
theorem natCard_mul_natCard (h : IsInternalCentralProductOver H K M) :
    Nat.card G * Nat.card M = Nat.card H * Nat.card K :=
  h.inf_eq ▸ h.isCentralProduct.natCard_mul_inf

/-- $p$-group closure for an internal central product. -/
theorem isPGroup (h : IsInternalCentralProductOver H K M) {p : ℕ}
    (hH : IsPGroup p H) (hK : IsPGroup p K) : IsPGroup p G :=
  h.isInternalAmalgamatedSemidirect.isPGroup hH hK

/-- Transport of `Subgroup.IsInternalCentralProductOver` along $e : G \simeq^* G'$. -/
theorem map_mulEquiv (h : IsInternalCentralProductOver H K M) (e : G ≃* G') :
    IsInternalCentralProductOver
      (H.map e.toMonoidHom) (K.map e.toMonoidHom) (M.map e.toMonoidHom) :=
  ⟨h.isCentralProduct.map_mulEquiv e,
    by rw [← Subgroup.map_inf_eq H K e.toMonoidHom e.injective, h.inf_eq]⟩

end IsInternalCentralProductOver

end Subgroup

namespace MulEquiv

variable {G G' : Type*} [Group G] [Group G']

private lemma map_symm_map (e : G ≃* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).map e.symm.toMonoidHom = H := by ext x; simp

/-- A group isomorphism preserves `Subgroup.IsInternalAmalgamatedSemidirect`. -/
theorem isInternalAmalgamatedSemidirect_map_iff (e : G ≃* G') {H K M : Subgroup G} :
    Subgroup.IsInternalAmalgamatedSemidirect
        (H.map e.toMonoidHom) (K.map e.toMonoidHom) (M.map e.toMonoidHom) ↔
      Subgroup.IsInternalAmalgamatedSemidirect H K M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hinv := h.map_mulEquiv e.symm; rwa [map_symm_map, map_symm_map, map_symm_map] at hinv

/-- A group isomorphism preserves `Subgroup.IsInternalCentralProductOver`. -/
theorem isInternalCentralProductOver_map_iff (e : G ≃* G') {H K M : Subgroup G} :
    Subgroup.IsInternalCentralProductOver
        (H.map e.toMonoidHom) (K.map e.toMonoidHom) (M.map e.toMonoidHom) ↔
      Subgroup.IsInternalCentralProductOver H K M := by
  simp only [Subgroup.isInternalCentralProductOver_iff_isCentralProduct,
    Subgroup.isCentralProduct_map_mulEquiv_iff,
    ← Subgroup.map_inf_eq H K e.toMonoidHom e.injective,
    (Subgroup.map_injective (show Function.Injective e.toMonoidHom from e.injective)).eq_iff]

end MulEquiv

end InternalAmalgamated

section ExternalAmalgamated

namespace Subgroup

variable {H K : Type*} [Group H] [Group K] {M : Subgroup H}

/-- The anti-diagonal subgroup $\{\langle m, \theta(m)^{-1}\rangle \mid m \in M\}$ inside
`SemidirectProduct H K ψ` under $\psi(\theta(m))(h) = m h m^{-1}$. -/
def amalgamatedSemidirectDiag (ψ : K →* MulAut H) (θ : M →* K)
    (h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹) :
    Subgroup (H ⋊[ψ] K) where
  carrier := {x : H ⋊[ψ] K | ∃ m : M, ⟨(m : H), (θ m)⁻¹⟩ = x}
  one_mem' := ⟨1, SemidirectProduct.ext rfl (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    refine ⟨m₂ * m₁, SemidirectProduct.ext ?_ ?_⟩
    · simp only [SemidirectProduct.mul_left, map_inv]
      have hinv : (ψ (θ m₁))⁻¹ (m₂ : H) = (m₁ : H)⁻¹ * (m₂ : H) * (m₁ : H) := by
        apply (ψ (θ m₁)).injective; rw [MulAut.apply_inv_self, h_compat₁]; group
      rw [hinv, Subgroup.coe_mul]; group
    · simp [mul_inv_rev]
  inv_mem' := by
    rintro _ ⟨m, rfl⟩
    refine ⟨m⁻¹, SemidirectProduct.ext ?_ ?_⟩
    · simp only [SemidirectProduct.inv_left, inv_inv, h_compat₁, Subgroup.coe_inv]; group
    · simp

/-- Definitional unfolding of `Subgroup.amalgamatedSemidirectDiag`. -/
theorem amalgamatedSemidirectDiag_def (ψ : K →* MulAut H) (θ : M →* K)
    (h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹) :
    (amalgamatedSemidirectDiag ψ θ h_compat₁ : Set (H ⋊[ψ] K)) =
      {x : H ⋊[ψ] K | ∃ m : M, ⟨(m : H), (θ m)⁻¹⟩ = x} := by rfl

/-- Membership characterization for `Subgroup.amalgamatedSemidirectDiag`. -/
@[simp, grind =]
theorem mem_amalgamatedSemidirectDiag_iff {ψ : K →* MulAut H} {θ : M →* K}
    {h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹} {x : H ⋊[ψ] K} :
    x ∈ amalgamatedSemidirectDiag ψ θ h_compat₁ ↔ ∃ m : M, ⟨(m : H), (θ m)⁻¹⟩ = x := Iff.rfl

/-- `Subgroup.amalgamatedSemidirectDiag` is normal in `SemidirectProduct H K ψ` under invariance
of $M$ and the two compatibility conditions. -/
theorem normal_amalgamatedSemidirectDiag (ψ : K →* MulAut H) (θ : M →* K)
    (hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M)
    (h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹)
    (h_compat₂ : ∀ (k : K) (m : M),
      θ ⟨ψ k m, hM_inv k ⟨m, m.property, rfl⟩⟩ = k * θ m * k⁻¹) :
    (amalgamatedSemidirectDiag ψ θ h_compat₁).Normal where
  conj_mem n hn g := by
    obtain ⟨m, rfl⟩ := mem_amalgamatedSemidirectDiag_iff.mp hn
    have hconj_inl : ∀ (m' : M) (h : H),
        SemidirectProduct.inl (φ := ψ) h * ⟨(m' : H), (θ m')⁻¹⟩ *
          (SemidirectProduct.inl (φ := ψ) h)⁻¹ = ⟨(m' : H), (θ m')⁻¹⟩ := fun m' h ↦ by
      have hinv : (ψ (θ m'))⁻¹ h⁻¹ = (m' : H)⁻¹ * h⁻¹ * (m' : H) := by
        apply (ψ (θ m')).injective; rw [MulAut.apply_inv_self, h_compat₁]; group
      ext
      · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
          SemidirectProduct.right_inl, map_one, MulAut.one_apply, SemidirectProduct.inv_left,
          inv_one, SemidirectProduct.mul_right, one_mul, map_inv, hinv]; group
      · simp
    let m' : M := ⟨ψ g.right m, hM_inv g.right ⟨m, m.property, rfl⟩⟩
    have hconj_inr :
        SemidirectProduct.inr (φ := ψ) g.right * ⟨(m : H), (θ m)⁻¹⟩ *
          (SemidirectProduct.inr (φ := ψ) g.right)⁻¹ = ⟨(m' : H), (θ m')⁻¹⟩ := by
      ext
      · simp [m']
      · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr,
          SemidirectProduct.inv_right, h_compat₂ g.right m, m']; group
    have hsplit : g * ⟨(m : H), (θ m)⁻¹⟩ * g⁻¹ =
        SemidirectProduct.inl (φ := ψ) g.left *
          (SemidirectProduct.inr (φ := ψ) g.right * ⟨(m : H), (θ m)⁻¹⟩ *
            (SemidirectProduct.inr (φ := ψ) g.right)⁻¹) *
          (SemidirectProduct.inl (φ := ψ) g.left)⁻¹ := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
      group
    rw [hsplit, hconj_inr, hconj_inl m' g.left]; exact ⟨m', rfl⟩

/-- Unconditional cardinality equality $|\Delta_{\psi,\theta}| = |M|$. -/
theorem natCard_amalgamatedSemidirectDiag (ψ : K →* MulAut H) (θ : M →* K)
    (h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹) :
    Nat.card ↥(amalgamatedSemidirectDiag ψ θ h_compat₁) = Nat.card M := by
  refine (Nat.card_congr ?_).symm
  exact
    { toFun := fun m ↦ ⟨⟨(m : H), (θ m)⁻¹⟩, ⟨m, rfl⟩⟩
      invFun := fun x ↦ ⟨x.val.left, by
        obtain ⟨m, hm⟩ :=
            mem_amalgamatedSemidirectDiag_iff.mp x.property; rw [← hm]; exact m.property⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun ⟨_, hx⟩ ↦ by
        obtain ⟨m, hm⟩ := mem_amalgamatedSemidirectDiag_iff.mp hx; subst hm; rfl }

/-- Normal closure of the anti-diagonal generators $\{\langle m, \theta(m)^{-1}\rangle \mid m \in
M\}$ in `SemidirectProduct H K ψ`. -/
@[expose] def amalgamatedSemidirectRel (ψ : K →* MulAut H) (θ : M →* K) :
    Subgroup (H ⋊[ψ] K) :=
  Subgroup.normalClosure {x : H ⋊[ψ] K | ∃ m : M, ⟨(m : H), (θ m)⁻¹⟩ = x}

/-- Definitional unfolding of `Subgroup.amalgamatedSemidirectRel`. -/
theorem amalgamatedSemidirectRel_def (ψ : K →* MulAut H) (θ : M →* K) :
    amalgamatedSemidirectRel ψ θ =
      Subgroup.normalClosure {x : H ⋊[ψ] K | ∃ m : M, ⟨(m : H), (θ m)⁻¹⟩ = x} := by rfl

/-- `Subgroup.amalgamatedSemidirectRel` is normal in `SemidirectProduct H K ψ`. -/
instance normal_amalgamatedSemidirectRel (ψ : K →* MulAut H) (θ : M →* K) :
    (amalgamatedSemidirectRel ψ θ).Normal := Subgroup.normalClosure_normal

/-- Under invariance of $M$ and compatibility, `amalgamatedSemidirectRel` coincides with
`amalgamatedSemidirectDiag`. -/
theorem amalgamatedSemidirectRel_eq_diag (ψ : K →* MulAut H) (θ : M →* K)
    (hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M)
    (h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹)
    (h_compat₂ : ∀ (k : K) (m : M),
      θ ⟨ψ k m, hM_inv k ⟨m, m.property, rfl⟩⟩ = k * θ m * k⁻¹) :
    amalgamatedSemidirectRel ψ θ = amalgamatedSemidirectDiag ψ θ h_compat₁ := by
  have := normal_amalgamatedSemidirectDiag ψ θ hM_inv h_compat₁ h_compat₂
  exact le_antisymm (Subgroup.normalClosure_le_normal fun _ hx ↦ hx)
    fun _ hx ↦ Subgroup.subset_normalClosure hx

/-- Membership characterization for `Subgroup.amalgamatedSemidirectRel` under compatibility. -/
theorem mem_amalgamatedSemidirectRel_iff (ψ : K →* MulAut H) (θ : M →* K)
    (hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M)
    (h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹)
    (h_compat₂ : ∀ (k : K) (m : M),
      θ ⟨ψ k m, hM_inv k ⟨m, m.property, rfl⟩⟩ = k * θ m * k⁻¹) {x : H ⋊[ψ] K} :
    x ∈ amalgamatedSemidirectRel ψ θ ↔ ∃ m : M, ⟨(m : H), (θ m)⁻¹⟩ = x := by
  rw [amalgamatedSemidirectRel_eq_diag ψ θ hM_inv h_compat₁ h_compat₂,
    mem_amalgamatedSemidirectDiag_iff]

/-- Invariance of $M$ and the second compatibility law imply that $\theta(M)$ is normal in $K$. -/
theorem theta_range_normal (ψ : K →* MulAut H) (θ : M →* K)
    (hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M)
    (h_compat₂ : ∀ (k : K) (m : M),
      θ ⟨ψ k m, hM_inv k ⟨m, m.property, rfl⟩⟩ = k * θ m * k⁻¹) : θ.range.Normal where
  conj_mem := by rintro _ ⟨m, rfl⟩ k; exact ⟨⟨ψ k m, hM_inv k ⟨m, m.property, rfl⟩⟩, h_compat₂ k m⟩

end Subgroup

namespace Group

/-- External amalgamated semidirect product $(H \rtimes_\psi K) / \langle\!\langle
\Delta_{\psi,\theta}\rangle\!\rangle$ along $M \le H$, $\psi : K \to^* \mathrm{MulAut}\ H$, and
$\theta : M \to^* K$. -/
@[expose] def AmalgamatedSemidirect {H K : Type*} [Group H] [Group K] {M : Subgroup H}
    (ψ : K →* MulAut H) (θ : M →* K) : Type _ :=
  (H ⋊[ψ] K) ⧸ Subgroup.amalgamatedSemidirectRel ψ θ

namespace AmalgamatedSemidirect

section General

variable {H K : Type*} [Group H] [Group K] {M : Subgroup H}
  (ψ : K →* MulAut H) (θ : M →* K)

/-- Group structure on `Group.AmalgamatedSemidirect ψ θ`. -/
instance instGroup : Group (AmalgamatedSemidirect ψ θ) :=
  inferInstanceAs (Group ((H ⋊[ψ] K) ⧸ Subgroup.amalgamatedSemidirectRel ψ θ))

/-- `Group.AmalgamatedSemidirect ψ θ` is finite whenever $H$ and $K$ are finite. -/
instance instFinite [Finite H] [Finite K] : Finite (AmalgamatedSemidirect ψ θ) :=
  have : Finite (H ⋊[ψ] K) := Finite.of_equiv (H × K) SemidirectProduct.equivProd.symm
  inferInstanceAs (Finite ((H ⋊[ψ] K) ⧸ Subgroup.amalgamatedSemidirectRel ψ θ))

/-- Canonical quotient homomorphism $H \rtimes_\psi K \to^* \mathrm{AmalgamatedSemidirect}\ \psi\
\theta$. -/
def mkHom : H ⋊[ψ] K →* AmalgamatedSemidirect ψ θ :=
  QuotientGroup.mk' (Subgroup.amalgamatedSemidirectRel ψ θ)

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.mkHom`. -/
theorem mkHom_def : mkHom ψ θ = QuotientGroup.mk' (Subgroup.amalgamatedSemidirectRel ψ θ) := by
  rfl

/-- `Group.AmalgamatedSemidirect.mkHom` is surjective. -/
theorem mkHom_surjective : Function.Surjective (mkHom ψ θ) :=
  QuotientGroup.mk'_surjective (Subgroup.amalgamatedSemidirectRel ψ θ)

/-- The kernel of `Group.AmalgamatedSemidirect.mkHom` is `Subgroup.amalgamatedSemidirectRel`. -/
@[simp]
theorem ker_mkHom : (mkHom ψ θ).ker = Subgroup.amalgamatedSemidirectRel ψ θ :=
  QuotientGroup.ker_mk' (Subgroup.amalgamatedSemidirectRel ψ θ)

/-- Canonical left factor homomorphism $H \to^* \mathrm{AmalgamatedSemidirect}\ \psi\ \theta$. -/
def inl : H →* AmalgamatedSemidirect ψ θ := (mkHom ψ θ).comp SemidirectProduct.inl

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.inl`. -/
theorem inl_def : inl ψ θ = (mkHom ψ θ).comp SemidirectProduct.inl := by rfl

/-- Pointwise evaluation of `Group.AmalgamatedSemidirect.inl` as `mkHom ⟨h, 1⟩`. -/
@[simp, grind =]
theorem inl_apply (h : H) : inl ψ θ h = mkHom ψ θ ⟨h, 1⟩ := by rfl

/-- Canonical right factor homomorphism $K \to^* \mathrm{AmalgamatedSemidirect}\ \psi\ \theta$. -/
def inr : K →* AmalgamatedSemidirect ψ θ := (mkHom ψ θ).comp SemidirectProduct.inr

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.inr`. -/
theorem inr_def : inr ψ θ = (mkHom ψ θ).comp SemidirectProduct.inr := by rfl

/-- Pointwise evaluation of `Group.AmalgamatedSemidirect.inr` as `mkHom ⟨1, k⟩`. -/
@[simp, grind =]
theorem inr_apply (k : K) : inr ψ θ k = mkHom ψ θ ⟨1, k⟩ := by rfl

/-- Decomposition of `mkHom ψ θ ⟨h, k⟩` as `inl ψ θ h * inr ψ θ k`. -/
theorem mkHom_pair (h : H) (k : K) : mkHom ψ θ ⟨h, k⟩ = inl ψ θ h * inr ψ θ k := by
  rw [inl_apply, inr_apply, ← map_mul]; congr 1; ext <;> simp

/-- The image of `inl` is a normal subgroup of `Group.AmalgamatedSemidirect ψ θ`. -/
theorem inl_range_normal : (inl ψ θ).range.Normal := by
  have hnorm : (SemidirectProduct.inl (φ := ψ)).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]; exact MonoidHom.normal_ker _
  rw [inl_def, MonoidHom.range_comp]
  exact hnorm.map (mkHom ψ θ) (mkHom_surjective ψ θ)

/-- The ranges of `inl` and `inr` generate `Group.AmalgamatedSemidirect ψ θ`. -/
theorem inl_range_sup_inr_range_eq_top : (inl ψ θ).range ⊔ (inr ψ θ).range = ⊤ := by
  rw [Subgroup.eq_top_iff']; intro q; obtain ⟨⟨h, k⟩, rfl⟩ := mkHom_surjective ψ θ q
  rw [mkHom_pair]; exact Subgroup.mul_mem_sup ⟨h, rfl⟩ ⟨k, rfl⟩

/-- The canonical embeddings identify $m \in M$ with $\theta(m) \in K$. -/
theorem inl_coe_eq_inr_theta (m : M) : inl ψ θ (m : H) = inr ψ θ (θ m) := by
  apply eq_of_mul_inv_eq_one
  rw [inl_apply, inr_apply, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, ker_mkHom]
  have hprod : (⟨(m : H), (1 : K)⟩ : H ⋊[ψ] K) * (⟨1, θ m⟩)⁻¹ = ⟨(m : H), (θ m)⁻¹⟩ := by
    ext <;> simp
  rw [hprod]; exact Subgroup.subset_normalClosure ⟨m, rfl⟩

/-- Conjugating `inl ψ θ h` by `inr ψ θ k` applies $\psi(k)(h)$. -/
theorem conj_inr_inl (k : K) (h : H) :
    inr ψ θ k * inl ψ θ h * (inr ψ θ k)⁻¹ = inl ψ θ (ψ k h) := by
  have hsem : SemidirectProduct.inr (φ := ψ) k * SemidirectProduct.inl (φ := ψ) h *
      (SemidirectProduct.inr (φ := ψ) k)⁻¹ = SemidirectProduct.inl (ψ k h) := by
    rw [← map_inv, ← SemidirectProduct.inl_aut]
  rw [inl_def, inr_def, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul,
    ← map_mul, hsem]; rfl

/-- If $H$ and $K$ are $p$-groups, then `Group.AmalgamatedSemidirect ψ θ` is a $p$-group. -/
theorem isPGroup {p : ℕ} (hH : IsPGroup p H) (hK : IsPGroup p K) :
    IsPGroup p (AmalgamatedSemidirect ψ θ) := by
  have hnorm : (SemidirectProduct.inl (φ := ψ)).range.Normal := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]; exact MonoidHom.normal_ker _
  have hL : IsPGroup p (SemidirectProduct.inl (φ := ψ)).range :=
    hH.of_equiv (MonoidHom.ofInjective SemidirectProduct.inl_injective)
  have hR : IsPGroup p (SemidirectProduct.inr (φ := ψ)).range :=
    hK.of_equiv (MonoidHom.ofInjective SemidirectProduct.inr_injective)
  have hsup_eq : (SemidirectProduct.inl (φ := ψ)).range ⊔
      (SemidirectProduct.inr (φ := ψ)).range = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro x; rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact Subgroup.mul_mem_sup ⟨x.left, rfl⟩ ⟨x.right, rfl⟩
  have hsemi : IsPGroup p (H ⋊[ψ] K) := by
    have hsup := IsPGroup.to_sup_of_normal_left hL hR
    rw [hsup_eq] at hsup; exact hsup.of_equiv Subgroup.topEquiv
  exact hsemi.of_surjective (mkHom ψ θ) (mkHom_surjective ψ θ)

section Compatibility

variable (hM_inv : ∀ k : K, M.map (ψ k).toMonoidHom ≤ M)
  (h_compat₁ : ∀ (m : M) (h : H), ψ (θ m) h = (m : H) * h * (m : H)⁻¹)
  (h_compat₂ : ∀ (k : K) (m : M), θ ⟨ψ k m, hM_inv k ⟨m, m.property, rfl⟩⟩ = k * θ m * k⁻¹)

include hM_inv h_compat₁ h_compat₂ in
/-- Under invariance and compatibility, the kernel of `mkHom` is
`Subgroup.amalgamatedSemidirectDiag`. -/
theorem ker_mkHom_eq_diag :
    (mkHom ψ θ).ker = Subgroup.amalgamatedSemidirectDiag ψ θ h_compat₁ :=
  (ker_mkHom ψ θ).trans (Subgroup.amalgamatedSemidirectRel_eq_diag ψ θ hM_inv h_compat₁ h_compat₂)

/-- Canonical isomorphism between the quotient by `Subgroup.amalgamatedSemidirectDiag` and
`Group.AmalgamatedSemidirect`. -/
def quotientDiagMulEquiv :
    let _ := Subgroup.normal_amalgamatedSemidirectDiag ψ θ hM_inv h_compat₁ h_compat₂
    (H ⋊[ψ] K) ⧸ Subgroup.amalgamatedSemidirectDiag ψ θ h_compat₁ ≃* AmalgamatedSemidirect ψ θ :=
  let _ := Subgroup.normal_amalgamatedSemidirectDiag ψ θ hM_inv h_compat₁ h_compat₂
  QuotientGroup.quotientMulEquivOfEq
    (Subgroup.amalgamatedSemidirectRel_eq_diag ψ θ hM_inv h_compat₁ h_compat₂).symm

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.quotientDiagMulEquiv`. -/
theorem quotientDiagMulEquiv_def :
    let _ := Subgroup.normal_amalgamatedSemidirectDiag ψ θ hM_inv h_compat₁ h_compat₂
    quotientDiagMulEquiv ψ θ hM_inv h_compat₁ h_compat₂ =
      QuotientGroup.quotientMulEquivOfEq
        (Subgroup.amalgamatedSemidirectRel_eq_diag ψ θ hM_inv h_compat₁ h_compat₂).symm := by rfl

/-- Evaluation of `quotientDiagMulEquiv` on a coset representative. -/
theorem quotientDiagMulEquiv_mk (x : H ⋊[ψ] K) :
    let _ := Subgroup.normal_amalgamatedSemidirectDiag ψ θ hM_inv h_compat₁ h_compat₂
    quotientDiagMulEquiv ψ θ hM_inv h_compat₁ h_compat₂ (QuotientGroup.mk x) = mkHom ψ θ x := by
  rfl

/-- Evaluation of the inverse of `quotientDiagMulEquiv` on `mkHom ψ θ x`. -/
theorem quotientDiagMulEquiv_symm_mk (x : H ⋊[ψ] K) :
    let _ := Subgroup.normal_amalgamatedSemidirectDiag ψ θ hM_inv h_compat₁ h_compat₂
    (quotientDiagMulEquiv ψ θ hM_inv h_compat₁ h_compat₂).symm (mkHom ψ θ x) =
      QuotientGroup.mk x := by rfl

include hM_inv h_compat₁ h_compat₂ in
/-- Under injectivity of $\theta$ and the compatibility laws, `inl` is injective. -/
theorem inl_injective (hθ_inj : Function.Injective θ) : Function.Injective (inl ψ θ) := by
  rw [injective_iff_map_eq_one]; intro h hh
  have hmem : (⟨h, 1⟩ : H ⋊[ψ] K) ∈ Subgroup.amalgamatedSemidirectRel ψ θ := by
    rwa [← ker_mkHom, MonoidHom.mem_ker, ← inl_apply]
  obtain ⟨m, hm⟩ :=
    (Subgroup.mem_amalgamatedSemidirectRel_iff ψ θ hM_inv h_compat₁ h_compat₂).mp hmem
  have hm_eq : m = 1 :=
    hθ_inj ((inv_eq_one.mp (congrArg SemidirectProduct.right hm)).trans (map_one θ).symm)
  have hl : (m : H) = h := congrArg SemidirectProduct.left hm
  rw [← hl, hm_eq, OneMemClass.coe_one]

include hM_inv h_compat₁ h_compat₂ in
/-- Under the compatibility laws, `inr` is injective. -/
theorem inr_injective : Function.Injective (inr ψ θ) := by
  rw [injective_iff_map_eq_one]; intro k hk
  have hmem : (⟨1, k⟩ : H ⋊[ψ] K) ∈ Subgroup.amalgamatedSemidirectRel ψ θ := by
    rwa [← ker_mkHom, MonoidHom.mem_ker, ← inr_apply]
  obtain ⟨m, hm⟩ :=
    (Subgroup.mem_amalgamatedSemidirectRel_iff ψ θ hM_inv h_compat₁ h_compat₂).mp hmem
  have hm1 : m = 1 := Subtype.ext (congrArg SemidirectProduct.left hm)
  have hr : (θ m)⁻¹ = k := congrArg SemidirectProduct.right hm
  rw [← hr, hm1, map_one, inv_one]

include hM_inv h_compat₁ h_compat₂ in
/-- The intersection `(inl ψ θ).range ⊓ (inr ψ θ).range` equals `M.map (inl ψ θ)`. -/
theorem inl_range_inf_inr_range :
    (inl ψ θ).range ⊓ (inr ψ θ).range = M.map (inl ψ θ) := by
  refine le_antisymm ?_ ?_
  · rintro q ⟨⟨h, rfl⟩, ⟨k, hk⟩⟩
    have hker : (⟨h, k⁻¹⟩ : H ⋊[ψ] K) ∈ Subgroup.amalgamatedSemidirectRel ψ θ := by
      rw [← ker_mkHom, MonoidHom.mem_ker, mkHom_pair, map_inv, hk, mul_inv_cancel]
    obtain ⟨m, hm⟩ :=
      (Subgroup.mem_amalgamatedSemidirectRel_iff ψ θ hM_inv h_compat₁ h_compat₂).mp hker
    exact ⟨m, m.property, congrArg (inl ψ θ) (congrArg SemidirectProduct.left hm)⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact ⟨⟨m, rfl⟩, ⟨θ ⟨m, hm⟩, (inl_coe_eq_inr_theta ψ θ ⟨m, hm⟩).symm⟩⟩

include hM_inv h_compat₁ h_compat₂ in
/-- `Group.AmalgamatedSemidirect ψ θ` is an internal amalgamated semidirect product of the images
of `inl` and `inr` over `M.map (inl ψ θ)`. -/
theorem isInternalAmalgamatedSemidirect :
    Subgroup.IsInternalAmalgamatedSemidirect
      (inl ψ θ).range (inr ψ θ).range (M.map (inl ψ θ)) :=
  ⟨inl_range_normal ψ θ, inl_range_sup_inr_range_eq_top ψ θ,
    inl_range_inf_inr_range ψ θ hM_inv h_compat₁ h_compat₂⟩

include hM_inv h_compat₁ h_compat₂ in
/-- Unconditional cardinality identity
`Nat.card (AmalgamatedSemidirect ψ θ) * Nat.card M = Nat.card H * Nat.card K`. -/
theorem natCard_mul_natCard :
    Nat.card (AmalgamatedSemidirect ψ θ) * Nat.card M = Nat.card H * Nat.card K := by
  rw [← Subgroup.natCard_amalgamatedSemidirectDiag ψ θ h_compat₁,
    ← Subgroup.amalgamatedSemidirectRel_eq_diag ψ θ hM_inv h_compat₁ h_compat₂,
    ← SemidirectProduct.card (N := H) (G := K) (φ := ψ)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

end Compatibility

section UniversalProperty

variable {D : Type*} [Group D]

/-- Homomorphism extensionality for `Group.AmalgamatedSemidirect ψ θ` on `inl` and `inr`. -/
theorem hom_ext {φ₁ φ₂ : AmalgamatedSemidirect ψ θ →* D}
    (hl : φ₁.comp (inl ψ θ) = φ₂.comp (inl ψ θ))
    (hr : φ₁.comp (inr ψ θ) = φ₂.comp (inr ψ θ)) : φ₁ = φ₂ := by
  ext q; obtain ⟨⟨h, k⟩, rfl⟩ := mkHom_surjective ψ θ q
  rw [mkHom_pair, map_mul, map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl h) (DFunLike.congr_fun hr k)

variable (f : H →* D) (g : K →* D)
  (hconj : ∀ (k : K) (h : H), f (ψ k h) = g k * f h * (g k)⁻¹)
  (hagree : ∀ m : M, f (m : H) = g (θ m))

/-- Universal property of `Group.AmalgamatedSemidirect`: any compatible pair $(f, g)$ with
$f(\psi(k)(h)) = g(k) f(h) g(k)^{-1}$ and $f(m) = g(\theta(m))$ descends to a homomorphism
`AmalgamatedSemidirect ψ θ →* D`. -/
def lift : AmalgamatedSemidirect ψ θ →* D :=
  QuotientGroup.lift (Subgroup.amalgamatedSemidirectRel ψ θ)
    (SemidirectProduct.lift f g fun k ↦ by ext h; exact hconj k h)
    (Subgroup.normalClosure_le_normal fun _ ⟨m, hm⟩ ↦ by
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← hm]
      change f (m : H) * g (θ m)⁻¹ = 1; rw [map_inv, hagree m, mul_inv_cancel])

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.lift`. -/
theorem lift_def (q : AmalgamatedSemidirect ψ θ) :
    lift ψ θ f g hconj hagree q =
      QuotientGroup.lift (Subgroup.amalgamatedSemidirectRel ψ θ)
        (SemidirectProduct.lift f g fun k ↦ by ext h; exact hconj k h)
        (Subgroup.normalClosure_le_normal fun _ ⟨m, hm⟩ ↦ by
          rw [SetLike.mem_coe, MonoidHom.mem_ker, ← hm]
          change f (m : H) * g (θ m)⁻¹ = 1; rw [map_inv, hagree m, mul_inv_cancel]) q := by rfl

/-- Evaluation of `lift` on `mkHom ψ θ x`. -/
@[simp, grind =]
theorem lift_mkHom (x : H ⋊[ψ] K) :
    lift ψ θ f g hconj hagree (mkHom ψ θ x) = f x.left * g x.right := by
  have hq : lift ψ θ f g hconj hagree (mkHom ψ θ x) =
      SemidirectProduct.lift f g (fun k ↦ by ext h; exact hconj k h) x :=
    QuotientGroup.lift_mk' (Subgroup.amalgamatedSemidirectRel ψ θ) _ x
  rw [hq]
  conv_lhs =>
    rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul, SemidirectProduct.lift_inl,
      SemidirectProduct.lift_inr]

/-- Evaluation of `lift` on `inl ψ θ h`. -/
@[grind =]
theorem lift_inl (h : H) : lift ψ θ f g hconj hagree (inl ψ θ h) = f h := by
  rw [inl_apply, lift_mkHom, map_one, mul_one]

/-- Evaluation of `lift` on `inr ψ θ k`. -/
@[grind =]
theorem lift_inr (k : K) : lift ψ θ f g hconj hagree (inr ψ θ k) = g k := by
  rw [inr_apply, lift_mkHom, map_one, one_mul]

/-- Restricting `lift` along `inl` recovers $f$. -/
@[simp, grind =]
theorem lift_comp_inl : (lift ψ θ f g hconj hagree).comp (inl ψ θ) = f := by
  ext h; exact lift_inl ψ θ f g hconj hagree h

/-- Restricting `lift` along `inr` recovers $g$. -/
@[simp, grind =]
theorem lift_comp_inr : (lift ψ θ f g hconj hagree).comp (inr ψ θ) = g := by
  ext k; exact lift_inr ψ θ f g hconj hagree k

include hconj hagree in
/-- Universal property (`∃!`) of `Group.AmalgamatedSemidirect ψ θ`. -/
theorem existsUnique_lift :
    ∃! F : AmalgamatedSemidirect ψ θ →* D, F.comp (inl ψ θ) = f ∧ F.comp (inr ψ θ) = g :=
  ⟨lift ψ θ f g hconj hagree,
    ⟨lift_comp_inl ψ θ f g hconj hagree, lift_comp_inr ψ θ f g hconj hagree⟩,
    fun _ ⟨hFl, hFr⟩ ↦ hom_ext ψ θ (hFl.trans (lift_comp_inl ψ θ f g hconj hagree).symm)
      (hFr.trans (lift_comp_inr ψ θ f g hconj hagree).symm)⟩

end UniversalProperty

/-- Uniqueness factorization for any homomorphism out of `Group.AmalgamatedSemidirect ψ θ`. -/
theorem lift_unique {D : Type*} [Group D] (F : AmalgamatedSemidirect ψ θ →* D) :
    F = lift ψ θ (F.comp (inl ψ θ)) (F.comp (inr ψ θ))
      (fun _ _ ↦ by simp only [MonoidHom.comp_apply, ← conj_inr_inl, map_mul, map_inv])
      (fun _ ↦ by simp only [MonoidHom.comp_apply, inl_coe_eq_inr_theta]) :=
  hom_ext ψ θ (lift_comp_inl ψ θ _ _ _ _).symm (lift_comp_inr ψ θ _ _ _ _).symm

section InternalComparison

/-- Canonical isomorphism between the external amalgamated semidirect product associated to an
internal decomposition $G = H \rtimes_M K$ and $G$ itself. -/
noncomputable def internalMulEquiv {G : Type*} [Group G] {H K M : Subgroup G}
    (h : Subgroup.IsInternalAmalgamatedSemidirect H K M) :
    AmalgamatedSemidirect h.conjAutHom h.rightInclusion ≃* G :=
  MulEquiv.ofBijective
    (lift h.conjAutHom h.rightInclusion H.subtype K.subtype
      (fun k x ↦ by
        simp only [Subgroup.coe_subtype,
          Subgroup.IsInternalAmalgamatedSemidirect.coe_conjAutHom_apply])
      (fun m ↦ show H.subtype ↑m = K.subtype (h.rightInclusion m) from rfl))
    ⟨by
      rw [injective_iff_map_eq_one]; intro q hq
      obtain ⟨⟨x, y⟩, rfl⟩ := mkHom_surjective h.conjAutHom h.rightInclusion q
      have hmul : (x : G) * (y : G) = 1 :=
        (lift_mkHom h.conjAutHom h.rightInclusion H.subtype K.subtype _ _ ⟨x, y⟩).symm.trans hq
      have hxK : (x : G) ∈ K := by rw [eq_inv_of_mul_eq_one_left hmul]; exact K.inv_mem y.property
      let m : M.subgroupOf H := ⟨x, h.inf_eq ▸ ⟨x.property, hxK⟩⟩
      have hy_eq : (h.rightInclusion m)⁻¹ = y := by
        ext; simp only [Subgroup.coe_inv,
          Subgroup.IsInternalAmalgamatedSemidirect.coe_rightInclusion_apply, m]
        exact (eq_inv_of_mul_eq_one_right hmul).symm
      rw [← MonoidHom.mem_ker, ker_mkHom]
      exact Subgroup.subset_normalClosure ⟨m, SemidirectProduct.ext rfl hy_eq⟩,
    fun g ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := h.exists_mul_eq g
      exact ⟨mkHom h.conjAutHom h.rightInclusion ⟨⟨x, hx⟩, ⟨y, hy⟩⟩,
        lift_mkHom h.conjAutHom h.rightInclusion H.subtype K.subtype _ _ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩⟩⟩

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.internalMulEquiv`. -/
theorem internalMulEquiv_def {G : Type*} [Group G] {H K M : Subgroup G}
    (h : Subgroup.IsInternalAmalgamatedSemidirect H K M) (q) :
    internalMulEquiv h q = lift h.conjAutHom h.rightInclusion H.subtype K.subtype
      (fun k x ↦ by
        simp only [Subgroup.coe_subtype,
          Subgroup.IsInternalAmalgamatedSemidirect.coe_conjAutHom_apply])
      (fun m ↦ show H.subtype ↑m = K.subtype (h.rightInclusion m) from rfl) q := by rfl

/-- `internalMulEquiv` maps `inl` to the subgroup inclusion $H \hookrightarrow G$. -/
@[grind =]
theorem internalMulEquiv_inl {G : Type*} [Group G] {H K M : Subgroup G}
    (h : Subgroup.IsInternalAmalgamatedSemidirect H K M) (x : H) :
    internalMulEquiv h (inl h.conjAutHom h.rightInclusion x) = (x : G) :=
  (internalMulEquiv_def h _).trans
    (lift_inl h.conjAutHom h.rightInclusion H.subtype K.subtype _ _ x)

/-- `internalMulEquiv` maps `inr` to the subgroup inclusion $K \hookrightarrow G$. -/
@[grind =]
theorem internalMulEquiv_inr {G : Type*} [Group G] {H K M : Subgroup G}
    (h : Subgroup.IsInternalAmalgamatedSemidirect H K M) (y : K) :
    internalMulEquiv h (inr h.conjAutHom h.rightInclusion y) = (y : G) :=
  (internalMulEquiv_def h _).trans
    (lift_inr h.conjAutHom h.rightInclusion H.subtype K.subtype _ _ y)

/-- `internalMulEquiv` maps `mkHom ⟨x, y⟩` to $(x : G) * (y : G)$. -/
@[grind =]
theorem internalMulEquiv_mkHom {G : Type*} [Group G] {H K M : Subgroup G}
    (h : Subgroup.IsInternalAmalgamatedSemidirect H K M) (x : H) (y : K) :
    internalMulEquiv h (mkHom h.conjAutHom h.rightInclusion ⟨x, y⟩) = (x : G) * (y : G) := by
  rw [mkHom_pair, map_mul, internalMulEquiv_inl, internalMulEquiv_inr]

end InternalComparison

section CentralComparison

/-- When $\psi = 1$, the first compatibility law forces $M \le Z(H)$. -/
theorem le_center_left_of_compat₁_one (θ : M →* K)
    (h_compat₁ : ∀ (m : M) (h : H), (1 : K →* MulAut H) (θ m) h = (m : H) * h * (m : H)⁻¹) :
    M ≤ Subgroup.center H := by
  intro m hm; rw [Subgroup.mem_center_iff]; intro h
  have h1 := h_compat₁ ⟨m, hm⟩ h
  simp only [MonoidHom.one_apply, MulAut.one_apply] at h1; exact eq_mul_inv_iff_mul_eq.mp h1

/-- When $\psi = 1$, the second compatibility law forces $\theta(M) \le Z(K)$. -/
theorem theta_range_le_center_of_compat₂_one (θ : M →* K)
    (h_compat₂ : ∀ (k : K) (m : M),
      θ ⟨(1 : K →* MulAut H) k m, by simp⟩ = k * θ m * k⁻¹) :
    θ.range ≤ Subgroup.center K := by
  rintro _ ⟨m, rfl⟩; rw [Subgroup.mem_center_iff]; intro k
  have h2 := h_compat₂ k m
  simp only [MonoidHom.one_apply, MulAut.one_apply] at h2; exact (eq_mul_inv_iff_mul_eq.mp h2).symm

variable (hθ_inj : Function.Injective θ)
  (h_compat₁ : ∀ (m : M) (h : H), (1 : K →* MulAut H) (θ m) h = (m : H) * h * (m : H)⁻¹)
  (h_compat₂ : ∀ (k : K) (m : M), θ ⟨(1 : K →* MulAut H) k m, by simp⟩ = k * θ m * k⁻¹)

/-- When $\psi = 1$ and $\theta$ is injective, `Group.AmalgamatedSemidirect 1 θ` is canonically
isomorphic to `Group.CentralProduct`. -/
noncomputable def centralProductMulEquiv :
    AmalgamatedSemidirect (1 : K →* MulAut H) θ ≃*
      Group.CentralProduct
        (le_center_left_of_compat₁_one θ h_compat₁)
        (theta_range_le_center_of_compat₂_one θ h_compat₂)
        (MonoidHom.ofInjective hθ_inj) :=
  let hZ₁ := le_center_left_of_compat₁_one θ h_compat₁
  let hZ₂ := theta_range_le_center_of_compat₂_one θ h_compat₂
  let eθ := MonoidHom.ofInjective hθ_inj
  let toCP : AmalgamatedSemidirect (1 : K →* MulAut H) θ →* Group.CentralProduct hZ₁ hZ₂ eθ :=
    lift (1 : K →* MulAut H) θ (Group.CentralProduct.inl hZ₁ hZ₂ eθ)
      (Group.CentralProduct.inr hZ₁ hZ₂ eθ)
      (fun k h ↦ by
        simp only [MonoidHom.one_apply, MulAut.one_apply]
        rw [(Group.CentralProduct.commute_inl_inr hZ₁ hZ₂ eθ h k).symm.eq, mul_inv_cancel_right])
      (fun m ↦ (Group.CentralProduct.inl_coe_eq_inr_theta hZ₁ hZ₂ eθ m).trans
        (congrArg (Group.CentralProduct.inr hZ₁ hZ₂ eθ) (MonoidHom.ofInjective_apply hθ_inj)))
  let ofCP : Group.CentralProduct hZ₁ hZ₂ eθ →* AmalgamatedSemidirect (1 : K →* MulAut H) θ :=
    QuotientGroup.lift (Subgroup.centralProductDiag hZ₁ hZ₂ eθ)
      ((mkHom (1 : K →* MulAut H) θ).comp SemidirectProduct.mulEquivProd.symm.toMonoidHom)
      (fun _ hx ↦ by
        obtain ⟨m, hm⟩ := Subgroup.mem_centralProductDiag_iff.mp hx; subst hm
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        change mkHom (1 : K →* MulAut H) θ ⟨(m : H), (eθ m : K)⁻¹⟩ = 1
        rw [MonoidHom.ofInjective_apply, ← MonoidHom.mem_ker, ker_mkHom]
        exact Subgroup.subset_normalClosure ⟨m, rfl⟩)
  { toFun := toCP, invFun := ofCP
    left_inv := fun q ↦ by
      obtain ⟨⟨h, k⟩, rfl⟩ := mkHom_surjective (1 : K →* MulAut H) θ q
      rw [mkHom_pair, map_mul, map_mul]
      have hl : ofCP (toCP (inl _ θ h)) = inl _ θ h := by
        rw [show toCP (inl _ θ h) = Group.CentralProduct.inl hZ₁ hZ₂ eθ h from
          lift_inl _ _ _ _ _ _ h, Group.CentralProduct.inl_apply, Group.CentralProduct.mkHom_def]
        exact (QuotientGroup.lift_mk' _ _ (h, (1 : K))).trans rfl
      have hr : ofCP (toCP (inr _ θ k)) = inr _ θ k := by
        rw [show toCP (inr _ θ k) = Group.CentralProduct.inr hZ₁ hZ₂ eθ k from
          lift_inr _ _ _ _ _ _ k, Group.CentralProduct.inr_apply, Group.CentralProduct.mkHom_def]
        exact (QuotientGroup.lift_mk' _ _ ((1 : H), k)).trans rfl
      rw [hl, hr]
    right_inv := fun q ↦ by
      obtain ⟨⟨h, k⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₁ hZ₂ eθ q
      have hmk : ofCP (Group.CentralProduct.mkHom hZ₁ hZ₂ eθ (h, k)) = mkHom _ θ ⟨h, k⟩ := by
        rw [Group.CentralProduct.mkHom_def]; exact QuotientGroup.lift_mk' _ _ (h, k)
      rw [hmk, mkHom_pair, map_mul,
        show toCP (inl _ θ h) = Group.CentralProduct.inl hZ₁ hZ₂ eθ h from lift_inl _ _ _ _ _ _ h,
        show toCP (inr _ θ k) = Group.CentralProduct.inr hZ₁ hZ₂ eθ k from lift_inr _ _ _ _ _ _ k,
        Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul]
      simp
    map_mul' := toCP.map_mul }

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.centralProductMulEquiv`. -/
theorem centralProductMulEquiv_def (q) :
    centralProductMulEquiv θ hθ_inj h_compat₁ h_compat₂ q =
      lift (1 : K →* MulAut H) θ
        (Group.CentralProduct.inl (le_center_left_of_compat₁_one θ h_compat₁)
          (theta_range_le_center_of_compat₂_one θ h_compat₂) (MonoidHom.ofInjective hθ_inj))
        (Group.CentralProduct.inr (le_center_left_of_compat₁_one θ h_compat₁)
          (theta_range_le_center_of_compat₂_one θ h_compat₂) (MonoidHom.ofInjective hθ_inj))
        (fun k h ↦ by
          simp only [MonoidHom.one_apply, MulAut.one_apply]
          rw [(Group.CentralProduct.commute_inl_inr _ _ _ h k).symm.eq, mul_inv_cancel_right])
        (fun m ↦ (Group.CentralProduct.inl_coe_eq_inr_theta _ _ _ m).trans
          (congrArg (Group.CentralProduct.inr _ _ _) (MonoidHom.ofInjective_apply hθ_inj))) q := by
  rfl

/-- `centralProductMulEquiv` maps `mkHom ⟨h, k⟩` to `Group.CentralProduct.mkHom (h, k)`. -/
@[grind =]
theorem centralProductMulEquiv_mkHom (h : H) (k : K) :
    centralProductMulEquiv θ hθ_inj h_compat₁ h_compat₂
        (mkHom (1 : K →* MulAut H) θ ⟨h, k⟩) =
      Group.CentralProduct.mkHom (le_center_left_of_compat₁_one θ h_compat₁)
        (theta_range_le_center_of_compat₂_one θ h_compat₂) (MonoidHom.ofInjective hθ_inj)
        (h, k) := by
  rw [centralProductMulEquiv_def, lift_mkHom, Group.CentralProduct.inl_apply,
    Group.CentralProduct.inr_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- `centralProductMulEquiv` identifies `inl` with `Group.CentralProduct.inl`. -/
@[grind =]
theorem centralProductMulEquiv_inl (h : H) :
    centralProductMulEquiv θ hθ_inj h_compat₁ h_compat₂ (inl (1 : K →* MulAut H) θ h) =
      Group.CentralProduct.inl (le_center_left_of_compat₁_one θ h_compat₁)
        (theta_range_le_center_of_compat₂_one θ h_compat₂) (MonoidHom.ofInjective hθ_inj) h := by
  rw [centralProductMulEquiv_def, lift_inl]

/-- `centralProductMulEquiv` identifies `inr` with `Group.CentralProduct.inr`. -/
@[grind =]
theorem centralProductMulEquiv_inr (k : K) :
    centralProductMulEquiv θ hθ_inj h_compat₁ h_compat₂ (inr (1 : K →* MulAut H) θ k) =
      Group.CentralProduct.inr (le_center_left_of_compat₁_one θ h_compat₁)
        (theta_range_le_center_of_compat₂_one θ h_compat₂) (MonoidHom.ofInjective hθ_inj) k := by
  rw [centralProductMulEquiv_def, lift_inr]

/-- When $\psi = 1$, the canonical factor images $\iota_1(H)$ and $\iota_2(K)$ form an internal
central product of `Group.AmalgamatedSemidirect 1 θ`. -/
theorem isCentralProduct_inl_inr_one :
    (inl (1 : K →* MulAut H) θ).range.IsCentralProduct
      (inr (1 : K →* MulAut H) θ).range := by
  rw [Subgroup.isCentralProduct_iff_sup_eq_top_and_commute]
  refine ⟨inl_range_sup_inr_range_eq_top (1 : K →* MulAut H) θ, ?_⟩
  rintro _ ⟨h, rfl⟩ _ ⟨k, rfl⟩
  have hconj := conj_inr_inl (1 : K →* MulAut H) θ k h
  simp only [MonoidHom.one_apply, MulAut.one_apply] at hconj
  exact (mul_inv_eq_iff_eq_mul.mp hconj).symm

/-- When $\psi = 1$ under the compatibility laws, `Group.AmalgamatedSemidirect 1 θ` is an internal
central product of $\iota_1(H)$ and $\iota_2(K)$ over $\iota_1(M)$. -/
theorem isInternalCentralProductOver_one
    (hM_inv : ∀ k : K, M.map ((1 : K →* MulAut H) k).toMonoidHom ≤ M)
    (h_compat₁ : ∀ (m : M) (h : H), (1 : K →* MulAut H) (θ m) h = (m : H) * h * (m : H)⁻¹)
    (h_compat₂ : ∀ (k : K) (m : M), θ ⟨(1 : K →* MulAut H) k m, by simp⟩ = k * θ m * k⁻¹) :
    Subgroup.IsInternalCentralProductOver (inl (1 : K →* MulAut H) θ).range
      (inr (1 : K →* MulAut H) θ).range (M.map (inl (1 : K →* MulAut H) θ)) :=
  ⟨isCentralProduct_inl_inr_one θ,
    inl_range_inf_inr_range (1 : K →* MulAut H) θ hM_inv h_compat₁ h_compat₂⟩

end CentralComparison

end General

end AmalgamatedSemidirect

end Group

end ExternalAmalgamated

section Witnesses

namespace DihedralGroup

/-- The rotation subgroup $\langle r_1 \rangle \le D_8$ (`DihedralGroup 4`). -/
def fourRotSubgroup : Subgroup (DihedralGroup 4) := Subgroup.zpowers (DihedralGroup.r 1)

/-- Definitional unfolding of `DihedralGroup.fourRotSubgroup`. -/
theorem fourRotSubgroup_def : fourRotSubgroup = Subgroup.zpowers (DihedralGroup.r 1) := by rfl

/-- Membership characterization of `DihedralGroup.fourRotSubgroup`. -/
@[simp, grind =]
theorem mem_fourRotSubgroup_iff {g : DihedralGroup 4} :
    g ∈ fourRotSubgroup ↔ ∃ i : ZMod 4, g = DihedralGroup.r i := by
  rw [fourRotSubgroup_def, Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨(k : ZMod 4), by simpa using hk.symm⟩,
    fun ⟨i, hi⟩ ↦ ⟨(i.val : ℤ), by simpa using hi.symm⟩⟩

/-- The Klein four-subgroup $\{1, r_2, s_0, s_2\} \le D_8$ (`DihedralGroup 4`). -/
def fourKleinSubgroup : Subgroup (DihedralGroup 4) where
  carrier := {g | g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> decide
  inv_mem' := by rintro a ha; rcases ha with rfl | rfl | rfl | rfl <;> decide

/-- Definitional unfolding of `DihedralGroup.fourKleinSubgroup`. -/
theorem fourKleinSubgroup_def :
    (fourKleinSubgroup : Set (DihedralGroup 4)) =
      {g | g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2} := by rfl

/-- Membership characterization of `DihedralGroup.fourKleinSubgroup`. -/
@[simp, grind =]
theorem mem_fourKleinSubgroup_iff {g : DihedralGroup 4} :
    g ∈ fourKleinSubgroup ↔ g = .r 0 ∨ g = .r 2 ∨ g = .sr 0 ∨ g = .sr 2 := Iff.rfl

private lemma mem_center_four_iff {g : DihedralGroup 4} :
    g ∈ Subgroup.center (DihedralGroup 4) ↔ g = .r 0 ∨ g = .r 2 := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two (by decide) (by decide),
    Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hsq : (DihedralGroup.r (4 / 2 : ℕ) : DihedralGroup 4) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, hsq, one_zpow]; rfl
    · right; rw [add_comm, zpow_add, zpow_mul, hsq, one_zpow, mul_one, zpow_one]; rfl
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- `DihedralGroup 4` ($D_8$) is an internal amalgamated semidirect product of `fourRotSubgroup`
and `fourKleinSubgroup` over its center. -/
theorem isInternalAmalgamatedSemidirect_four :
    Subgroup.IsInternalAmalgamatedSemidirect
      fourRotSubgroup fourKleinSubgroup (Subgroup.center (DihedralGroup 4)) := by
  refine ⟨⟨fun x hx g ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := mem_fourRotSubgroup_iff.mp hx
    rcases g with j | j
    · exact mem_fourRotSubgroup_iff.mpr ⟨i, by simp⟩
    · exact mem_fourRotSubgroup_iff.mpr ⟨-i, by simp⟩
  · rw [Subgroup.eq_top_iff']
    rintro (i | i)
    · exact Subgroup.mem_sup_left (mem_fourRotSubgroup_iff.mpr ⟨i, rfl⟩)
    · have hprod : DihedralGroup.sr i = DihedralGroup.r (-i) * DihedralGroup.sr 0 := by simp
      rw [hprod]
      exact Subgroup.mul_mem_sup (mem_fourRotSubgroup_iff.mpr ⟨-i, rfl⟩)
        (mem_fourKleinSubgroup_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))
  · ext g
    rw [Subgroup.mem_inf, mem_fourRotSubgroup_iff, mem_fourKleinSubgroup_iff, mem_center_four_iff]
    constructor
    · rintro ⟨⟨_, rfl⟩, h | h | h | h⟩
      · exact Or.inl h
      · exact Or.inr h
      · injection h
      · injection h
    · rintro (rfl | rfl)
      · exact ⟨⟨0, rfl⟩, Or.inl rfl⟩
      · exact ⟨⟨2, rfl⟩, Or.inr (Or.inl rfl)⟩

/-- `DihedralGroup 4` is not an internal central product of `fourRotSubgroup` and
`fourKleinSubgroup` over its center. -/
theorem not_isInternalCentralProductOver_four :
    ¬ Subgroup.IsInternalCentralProductOver
      fourRotSubgroup fourKleinSubgroup (Subgroup.center (DihedralGroup 4)) := fun h ↦
  (by decide : DihedralGroup.r 1 * DihedralGroup.sr 0 ≠ DihedralGroup.sr 0 * DihedralGroup.r 1)
    (h.commute (mem_fourRotSubgroup_iff.mpr ⟨1, rfl⟩)
      (mem_fourKleinSubgroup_iff.mpr (Or.inr (Or.inr (Or.inl rfl))))).eq

/-- `fourRotSubgroup` is a proper subgroup of `DihedralGroup 4`. -/
theorem fourRotSubgroup_ne_top : fourRotSubgroup ≠ ⊤ := fun h ↦ by
  obtain ⟨_, hi⟩ := mem_fourRotSubgroup_iff.mp (h ▸ Subgroup.mem_top (DihedralGroup.sr 0))
  injection hi

/-- `fourKleinSubgroup` is a proper subgroup of `DihedralGroup 4`. -/
theorem fourKleinSubgroup_ne_top : fourKleinSubgroup ≠ ⊤ := fun h ↦ by
  have hr : DihedralGroup.r 1 ∈ fourKleinSubgroup := h ▸ Subgroup.mem_top _
  rw [mem_fourKleinSubgroup_iff] at hr
  rcases hr with hr | hr | hr | hr <;> exact (by decide : ¬ _) hr

/-- The center of `DihedralGroup 4` is nontrivial. -/
theorem center_four_ne_bot : Subgroup.center (DihedralGroup 4) ≠ ⊥ := fun h ↦ by
  have hr : DihedralGroup.r 2 ∈ (⊥ : Subgroup (DihedralGroup 4)) :=
    h ▸ mem_center_four_iff.mpr (Or.inr rfl)
  rw [Subgroup.mem_bot] at hr
  exact (by decide : (DihedralGroup.r 2 : DihedralGroup 4) ≠ 1) hr

/-- The center of `DihedralGroup 4` has cardinality $2$. -/
theorem natCard_four_center : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
  have hmul := isInternalAmalgamatedSemidirect_four.natCard_mul_natCard
  have hcardH : Nat.card fourRotSubgroup = 4 := by
    rw [fourRotSubgroup_def, Nat.card_zpowers, DihedralGroup.orderOf_r_one]
  have hcardK : Nat.card fourKleinSubgroup = 4 := by
    have heq : fourKleinSubgroup ≃ Fin 4 :=
      { toFun := fun x ↦
          if x.val = .r 0 then 0 else if x.val = .r 2 then 1 else if x.val = .sr 0 then 2 else 3
        invFun := fun
          | 0 => ⟨.r 0, Or.inl rfl⟩ | 1 => ⟨.r 2, Or.inr (Or.inl rfl)⟩
          | 2 => ⟨.sr 0, Or.inr (Or.inr (Or.inl rfl))⟩
          | 3 => ⟨.sr 2, Or.inr (Or.inr (Or.inr rfl))⟩
        left_inv := fun ⟨_, hg⟩ ↦ by
          rcases mem_fourKleinSubgroup_iff.mp hg with rfl | rfl | rfl | rfl <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [DihedralGroup.nat_card, hcardH, hcardK] at hmul; omega

/-- External-to-internal isomorphism realizing `DihedralGroup 4` as an amalgamated semidirect
product of `fourRotSubgroup` by `fourKleinSubgroup` over `Subgroup.center (DihedralGroup 4)`. -/
@[expose] noncomputable def fourInternalMulEquiv :
    Group.AmalgamatedSemidirect
        isInternalAmalgamatedSemidirect_four.conjAutHom
        isInternalAmalgamatedSemidirect_four.rightInclusion ≃* DihedralGroup 4 :=
  Group.AmalgamatedSemidirect.internalMulEquiv isInternalAmalgamatedSemidirect_four

/-- Definitional unfolding of `DihedralGroup.fourInternalMulEquiv`. -/
theorem fourInternalMulEquiv_def :
    fourInternalMulEquiv =
      Group.AmalgamatedSemidirect.internalMulEquiv isInternalAmalgamatedSemidirect_four := by rfl

end DihedralGroup

namespace Subgroup

/-- Negative witness: on any nontrivial group $G$, $(\bot, \bot, \bot)$ is not an internal
amalgamated semidirect product. -/
theorem not_isInternalAmalgamatedSemidirect_bot (G : Type*) [Group G] [Nontrivial G] :
    ¬ IsInternalAmalgamatedSemidirect (⊥ : Subgroup G) ⊥ ⊥ := fun h ↦ by
  have hsup := h.sup_eq_top; rw [bot_sup_eq] at hsup; exact bot_ne_top hsup

end Subgroup

namespace Group.AmalgamatedSemidirect

/-- The order-$2$ subgroup $2 \mathbb{Z}/4\mathbb{Z}$ inside `Multiplicative (ZMod 4)`. -/
def zmod4Sub : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.zmod4Sub`. -/
theorem zmod4Sub_def : zmod4Sub = Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by rfl

/-- Membership characterization of `Group.AmalgamatedSemidirect.zmod4Sub`. -/
@[simp, grind =]
theorem mem_zmod4Sub_iff {x : Multiplicative (ZMod 4)} :
    x ∈ zmod4Sub ↔ x = 1 ∨ x = Multiplicative.ofAdd 2 := by
  rw [zmod4Sub_def, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hsq : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, hsq, one_zpow]
    · right; rw [add_comm, zpow_add, zpow_mul, hsq, one_zpow, mul_one, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- `zmod4Sub` has cardinality $2$. -/
theorem natCard_zmod4Sub : Nat.card zmod4Sub = 2 := by
  rw [zmod4Sub_def, Nat.card_zpowers]; exact orderOf_eq_prime (by decide) (by decide)

/-- Action of `Multiplicative (ZMod 4)` on itself by inversion modulo $2$. -/
def zmod4InvAction : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)) where
  toFun k :=
    if (Multiplicative.toAdd k).val % 2 = 0 then 1 else MulEquiv.inv (Multiplicative (ZMod 4))
  map_one' := by simp
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective b
    ext z; obtain ⟨w, rfl⟩ := Multiplicative.ofAdd.surjective z
    fin_cases x <;> fin_cases y <;> fin_cases w <;> rfl

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.zmod4InvAction`. -/
theorem zmod4InvAction_def (k x : Multiplicative (ZMod 4)) :
    zmod4InvAction k x = if (Multiplicative.toAdd k).val % 2 = 0 then x else x⁻¹ := by
  change (if (Multiplicative.toAdd k).val % 2 = 0 then (1 : MulAut (Multiplicative (ZMod 4)))
    else MulEquiv.inv (Multiplicative (ZMod 4))) x = _
  split_ifs <;> rfl

/-- Evaluation of `zmod4InvAction` at `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem zmod4InvAction_apply_ofAdd_one (x : Multiplicative (ZMod 4)) :
    zmod4InvAction (Multiplicative.ofAdd 1) x = x⁻¹ := by rw [zmod4InvAction_def]; rfl

/-- The action `zmod4InvAction` is nontrivial ($\psi \neq 1$). -/
theorem zmod4InvAction_ne_one : zmod4InvAction ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun f ↦ f (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)) h
  rw [zmod4InvAction_apply_ofAdd_one, MonoidHom.one_apply, MulAut.one_apply] at h1
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠ Multiplicative.ofAdd 1) h1

/-- Canonical inclusion of `zmod4Sub` into `Multiplicative (ZMod 4)`. -/
def zmod4Theta : zmod4Sub →* Multiplicative (ZMod 4) := zmod4Sub.subtype

/-- Definitional unfolding of `Group.AmalgamatedSemidirect.zmod4Theta`. -/
theorem zmod4Theta_def : zmod4Theta = zmod4Sub.subtype := by rfl

/-- `zmod4Theta` is injective. -/
theorem zmod4Theta_injective : Function.Injective zmod4Theta := Subtype.coe_injective

/-- `zmod4Sub` is invariant under `zmod4InvAction`. -/
theorem zmod4Sub_map_invAction_le (k : Multiplicative (ZMod 4)) :
    zmod4Sub.map (zmod4InvAction k).toMonoidHom ≤ zmod4Sub := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k', rfl⟩ := Multiplicative.ofAdd.surjective k
  rw [MulEquiv.coe_toMonoidHom, zmod4InvAction_def, mem_zmod4Sub_iff]
  rcases mem_zmod4Sub_iff.mp hx with rfl | rfl <;> fin_cases k' <;> decide

/-- First compatibility law for `(zmod4InvAction, zmod4Theta)`. -/
theorem zmod4InvAction_compat₁ (m : zmod4Sub) (h : Multiplicative (ZMod 4)) :
    zmod4InvAction (zmod4Theta m) h =
      (m : Multiplicative (ZMod 4)) * h * (m : Multiplicative (ZMod 4))⁻¹ := by
  rcases m with ⟨x, hx⟩; obtain ⟨h', rfl⟩ := Multiplicative.ofAdd.surjective h
  change zmod4InvAction x (Multiplicative.ofAdd h') = x * Multiplicative.ofAdd h' * x⁻¹
  rw [zmod4InvAction_def]
  rcases mem_zmod4Sub_iff.mp hx with rfl | rfl <;> fin_cases h' <;> decide

/-- Second compatibility law for `(zmod4InvAction, zmod4Theta)`. -/
theorem zmod4InvAction_compat₂ (k : Multiplicative (ZMod 4)) (m : zmod4Sub) :
    zmod4Theta ⟨zmod4InvAction k m, zmod4Sub_map_invAction_le k ⟨m, m.property, rfl⟩⟩ =
      k * zmod4Theta m * k⁻¹ := by
  rcases m with ⟨x, hx⟩; obtain ⟨k', rfl⟩ := Multiplicative.ofAdd.surjective k
  change zmod4InvAction (Multiplicative.ofAdd k') x =
    Multiplicative.ofAdd k' * x * (Multiplicative.ofAdd k')⁻¹
  rw [zmod4InvAction_def]
  rcases mem_zmod4Sub_iff.mp hx with rfl | rfl <;> fin_cases k' <;> decide

/-- External non-central amalgamated semidirect product of `Multiplicative (ZMod 4)` by itself
over `zmod4Sub` ($2 \mathbb{Z}/4\mathbb{Z}$) with inversion action. -/
abbrev zmod4Group : Type := AmalgamatedSemidirect zmod4InvAction zmod4Theta

/-- `zmod4Group` has cardinality $8$. -/
theorem natCard_zmod4Group : Nat.card zmod4Group = 8 := by
  have hmul := natCard_mul_natCard zmod4InvAction zmod4Theta
    zmod4Sub_map_invAction_le zmod4InvAction_compat₁ zmod4InvAction_compat₂
  have h4 : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have h2 : Nat.card (↥zmod4Sub) = 2 := natCard_zmod4Sub
  rw [h2, h4] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) (by rw [hmul])

/-- `zmod4Group` is a $2$-group. -/
theorem isPGroup_two_zmod4Group : IsPGroup 2 zmod4Group :=
  have hp : IsPGroup 2 (Multiplicative (ZMod 4)) := IsPGroup.of_card (n := 2) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide)
  isPGroup zmod4InvAction zmod4Theta hp hp

/-- `zmod4Group` is noncommutative (hence a non-central external amalgamated semidirect product). -/
theorem not_isMulCommutative_zmod4Group : ¬ IsMulCommutative zmod4Group := by
  intro hcomm
  have hinj := inl_injective zmod4InvAction zmod4Theta zmod4Sub_map_invAction_le
    zmod4InvAction_compat₁ zmod4InvAction_compat₂ zmod4Theta_injective
  have h1 := conj_inr_inl zmod4InvAction zmod4Theta
    (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have hmul : inr zmod4InvAction zmod4Theta (Multiplicative.ofAdd 1) *
      inl zmod4InvAction zmod4Theta (Multiplicative.ofAdd 1) *
      (inr zmod4InvAction zmod4Theta (Multiplicative.ofAdd 1))⁻¹ =
      inl zmod4InvAction zmod4Theta (Multiplicative.ofAdd 1) := by
    rw [hcomm.is_comm.comm (inr zmod4InvAction zmod4Theta (Multiplicative.ofAdd 1)),
      mul_assoc, mul_inv_cancel, mul_one]
  rw [hmul, zmod4InvAction_apply_ofAdd_one] at h1
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠ Multiplicative.ofAdd 1)
    (hinj h1.symm)

/-- `zmod4Group` is an extraspecial $2$-group of order $2^3$ (realizing $Q_8$). -/
theorem isExtraspecialPGroup_two_zmod4Group : IsExtraspecialPGroup 2 zmod4Group := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube
    natCard_zmod4Group).mpr not_isMulCommutative_zmod4Group

/-- Sharpness witness for `inl_injective`: dropping injectivity of $\theta$ (e.g. taking $\theta =
1$ on $2 \mathbb{Z}/4\mathbb{Z}$ with trivial action) causes `inl` to fail to be injective. -/
theorem not_inl_injective_zmod4_trivTheta :
    ¬ Function.Injective (inl (1 : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)))
      (1 : zmod4Sub →* Multiplicative (ZMod 4))) := by
  intro hinj
  have h2 := inl_coe_eq_inr_theta
    (1 : Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 4)))
    (1 : zmod4Sub →* Multiplicative (ZMod 4))
    ⟨Multiplicative.ofAdd 2, mem_zmod4Sub_iff.mpr (Or.inr rfl)⟩
  simp only [MonoidHom.one_apply, map_one] at h2
  exact (by decide : (Multiplicative.ofAdd (2 : ZMod 4)) ≠ 1) (hinj (h2.trans (map_one _).symm))

end Group.AmalgamatedSemidirect

end Witnesses

end
