module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Compact-Open Averaging, Exactness of Invariants, and Subquotient Admissibility

Over a field `k` of characteristic zero, every compact open subgroup `K` of a topological group `G`
admits a canonical idempotent `K`-averaging projector `Representation.smoothAverage` onto the
`K`-invariants of any smooth representation. Its kernel coincides with the `K`-coinvariant kernel
`Coinvariants.ker`, and it commutes with every `K`-equivariant linear map.

Consequently, taking `K`-invariants is exact on smooth representations, and admissibility is stable
under smooth short exact sequences.

## Main declarations

* `Representation.smoothAverage`: normalized compact-open averaging projector onto `K`-invariants
  of a smooth representation in characteristic zero, together with
  `Representation.smoothAverage_eq_of_fintype_quotient`,
  `Representation.smoothAverage_eq_of_open_normal`,
  `Representation.smoothAverage_mem_invariants`,
  `Representation.isCompl_invariants_ker_smoothAverage`,
  `Representation.mem_coinvariantsKer_of_smoothAverage_eq_zero`, and
  `Representation.ker_smoothAverage`.
* `LinearMap.map_smoothAverage_of_comm`, `Representation.IntertwiningMap.map_smoothAverage`:
  commutation of `smoothAverage` with `K`-equivariant and `G`-equivariant linear maps.
* `Representation.invariants_surjective_of_surjective`,
  `Representation.invariants_exact_of_exact`: exactness of compact-open invariants on smooth
  representations.
* `Representation.isAdmissible_iff_of_shortExact`: stability of admissibility under short exact
  sequences with smooth middle term.
-/

public section

namespace Representation

/-! ### Compact-open averaging projector -/

section AverageMapAux

variable {k : Type*} [CommRing k]

private theorem averageMap_apply_aux {Q W : Type*} [Group Q] [Fintype Q]
    [Invertible (Fintype.card Q : k)] [AddCommGroup W] [Module k W]
    (τ : Representation k Q W) (w : W) :
    τ.averageMap w = ⅟(Fintype.card Q : k) • ∑ g : Q, τ g w := by
  simp [averageMap, GroupAlgebra.average, map_sum, LinearMap.sum_apply]

private theorem averageMap_apply_ρ_aux {Q W : Type*} [Group Q] [Fintype Q]
    [Invertible (Fintype.card Q : k)] [AddCommGroup W] [Module k W]
    (τ : Representation k Q W) (g : Q) (w : W) :
    τ.averageMap (τ g w) = τ.averageMap w := by
  rw [averageMap_apply_aux, averageMap_apply_aux]
  congr 1
  simp_rw [← mul_apply_eq_comp, ← map_mul]
  exact Fintype.sum_bijective (· * g) (Group.mulRight_bijective g) _ _ fun _ ↦ rfl

end AverageMapAux

section SmoothAverageAux

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [AddCommGroup V] [Module k V]

/-- Finite-group averaging is unchanged by inflation along a surjective group homomorphism. -/
private theorem averageMap_comp_of_surjective {Q₁ Q₂ W : Type*} [Group Q₁] [Fintype Q₁]
    [Group Q₂] [Fintype Q₂] [AddCommGroup W] [Module k W]
    (τ : Representation k Q₂ W) (φ : Q₁ →* Q₂) (hφ : Function.Surjective φ) (w : W) :
    have : Invertible (Fintype.card Q₁ : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have : Invertible (Fintype.card Q₂ : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    averageMap (τ.comp φ) w = τ.averageMap w := by
  intro _ _
  have h1 : averageMap (τ.comp φ) (τ.averageMap w) = τ.averageMap w :=
    averageMap_id (τ.comp φ) _ fun x ↦ τ.averageMap_invariant w (φ x)
  have hstep : ∀ g : Q₂, averageMap (τ.comp φ) (τ g w) = averageMap (τ.comp φ) w := by
    intro g
    obtain ⟨x, rfl⟩ := hφ g
    exact averageMap_apply_ρ_aux (τ.comp φ) x w
  have h2 : averageMap (τ.comp φ) (τ.averageMap w) = averageMap (τ.comp φ) w := by
    rw [averageMap_apply_aux τ, map_smul, map_sum]
    simp only [hstep, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, invOf_mul_self, one_smul]
  exact h2.symm.trans h1

/-- Auxiliary coset average over a finite quotient `K.toSubgroup ⧸ N` on `N`-invariants. -/
private noncomputable def quotAvgAux (ρ : Representation k G V) (K : OpenSubgroup G)
    (N : Subgroup K.toSubgroup) [N.Normal] [Fintype (K.toSubgroup ⧸ N)]
    {v : V} (hv : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V :=
  let _ : Invertible (Fintype.card (K.toSubgroup ⧸ N) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N).averageMap ⟨v, hv⟩ :
    invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype))

private theorem quotAvgAux_eq_of_le (ρ : Representation k G V) (K : OpenSubgroup G)
    {M N : Subgroup K.toSubgroup} [M.Normal] [N.Normal]
    [Fintype (K.toSubgroup ⧸ M)] [Fintype (K.toSubgroup ⧸ N)] (hMN : M ≤ N)
    {v : V} (hvM : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp M.subtype))
    (hvN : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) :
    quotAvgAux ρ K M hvM = quotAvgAux ρ K N hvN := by
  let ρK : Representation k K.toSubgroup V := ρ.comp K.toSubgroup.subtype
  let _ : Invertible (Fintype.card (K.toSubgroup ⧸ M) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let _ : Invertible (Fintype.card (K.toSubgroup ⧸ N) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let φ : (K.toSubgroup ⧸ M) →* (K.toSubgroup ⧸ N) :=
    QuotientGroup.map M N (MonoidHom.id K.toSubgroup) hMN
  have hφ : Function.Surjective φ := by
    intro q
    induction q using QuotientGroup.induction_on with | H x => ?_
    exact ⟨x, rfl⟩
  have hinc : invariants (ρK.comp N.subtype) ≤ invariants (ρK.comp M.subtype) :=
    fun _ hw m ↦ hw ⟨m.val, hMN m.property⟩
  let ι : IntertwiningMap ((quotientToInvariants ρK N).comp φ) (quotientToInvariants ρK M) :=
    { toLinearMap := Submodule.inclusion hinc
      isIntertwining' q := by
        induction q using QuotientGroup.induction_on with | H x => ?_
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        rfl }
  have hcomm : ι (averageMap ((quotientToInvariants ρK N).comp φ) ⟨v, hvN⟩) =
      (quotientToInvariants ρK M).averageMap (ι ⟨v, hvN⟩) := by
    simp only [averageMap_apply_aux, map_smul, map_sum, IntertwiningMap.isIntertwining]
  have hsurj := averageMap_comp_of_surjective (quotientToInvariants ρK N) φ hφ ⟨v, hvN⟩
  rw [hsurj] at hcomm
  exact (congrArg Subtype.val hcomm).symm

private theorem quotAvgAux_indep (ρ : Representation k G V) (K : OpenSubgroup G)
    (N₁ N₂ : Subgroup K.toSubgroup) [N₁.Normal] [N₂.Normal]
    [Fintype (K.toSubgroup ⧸ N₁)] [Fintype (K.toSubgroup ⧸ N₂)]
    {v : V} (hv₁ : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N₁.subtype))
    (hv₂ : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N₂.subtype)) :
    quotAvgAux ρ K N₁ hv₁ = quotAvgAux ρ K N₂ hv₂ := by
  have : N₁.FiniteIndex := N₁.finiteIndex_of_finite_quotient
  have : N₂.FiniteIndex := N₂.finiteIndex_of_finite_quotient
  let M : Subgroup K.toSubgroup := N₁ ⊓ N₂
  have : M.Normal := Subgroup.normal_inf_normal N₁ N₂
  have : M.FiniteIndex := inferInstance
  let _ : Fintype (K.toSubgroup ⧸ M) := Fintype.ofFinite (K.toSubgroup ⧸ M)
  have hvM : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp M.subtype) :=
    fun m ↦ hv₁ ⟨m.val, m.property.1⟩
  exact (quotAvgAux_eq_of_le ρ K inf_le_left hvM hv₁).symm.trans
    (quotAvgAux_eq_of_le ρ K inf_le_right hvM hv₂)

end SmoothAverageAux

section SmoothAverageOpenNormal

variable {k G V : Type*} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V]

private theorem exists_open_normal_fixing (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) :
    ∃ N : Subgroup K.toSubgroup, N.Normal ∧ IsOpen (N : Set K.toSubgroup) ∧
      v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype) := by
  let H : Subgroup K.toSubgroup := (ρ.stabilizer v).subgroupOf K.toSubgroup
  have hHopen : IsOpen (H : Set K.toSubgroup) :=
    K.toSubgroup.subgroupOf_isOpen (ρ.stabilizer v) ((isSmooth_iff ρ).mp hρ v)
  refine ⟨H.normalCore, inferInstance,
    isOpen_normalCore_of_isOpen_subgroup hK H hHopen, fun n ↦ ?_⟩
  exact H.normalCore_le n.property

end SmoothAverageOpenNormal

section SmoothAverage

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module k V]

private noncomputable def smoothAverageFun (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) : V := by
  classical
  let hex := exists_open_normal_fixing ρ hρ K hK v
  let N := hex.choose
  have : N.Normal := hex.choose_spec.1
  have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hex.choose_spec.2.1
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite (K.toSubgroup ⧸ N)
  exact quotAvgAux ρ K N hex.choose_spec.2.2

private theorem smoothAverageFun_eq_quotAvgAux (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (N : Subgroup K.toSubgroup) [N.Normal] [Fintype (K.toSubgroup ⧸ N)]
    {v : V} (hv : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) :
    smoothAverageFun ρ hρ K hK v = quotAvgAux ρ K N hv := by
  classical
  dsimp only [smoothAverageFun]
  let hex := exists_open_normal_fixing ρ hρ K hK v
  let N₀ := hex.choose
  have : N₀.Normal := hex.choose_spec.1
  have : N₀.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N₀ hex.choose_spec.2.1
  let _ : Fintype (K.toSubgroup ⧸ N₀) := Fintype.ofFinite _
  exact quotAvgAux_indep ρ K N₀ N hex.choose_spec.2.2 hv

/-- The canonical `K`-equivariant idempotent averaging projector `V →ₗ[k] V` onto `V^K` for a
smooth representation `ρ` over a field of characteristic zero and a compact open subgroup `K`. -/
noncomputable def smoothAverage (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) : V →ₗ[k] V where
  toFun := smoothAverageFun ρ hρ K hK
  map_add' v₁ v₂ := by
    classical
    obtain ⟨N₁, _, hN₁, hv₁⟩ := exists_open_normal_fixing ρ hρ K hK v₁
    obtain ⟨N₂, _, hN₂, hv₂⟩ := exists_open_normal_fixing ρ hρ K hK v₂
    have : N₁.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N₁ hN₁
    have : N₂.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N₂ hN₂
    let M : Subgroup K.toSubgroup := N₁ ⊓ N₂
    have : M.Normal := Subgroup.normal_inf_normal N₁ N₂
    have : M.FiniteIndex := inferInstance
    let _ : Fintype (K.toSubgroup ⧸ M) := Fintype.ofFinite _
    have hm₁ : v₁ ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp M.subtype) :=
      fun m ↦ hv₁ ⟨m.val, m.property.1⟩
    have hm₂ : v₂ ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp M.subtype) :=
      fun m ↦ hv₂ ⟨m.val, m.property.2⟩
    rw [smoothAverageFun_eq_quotAvgAux ρ hρ K hK M (Submodule.add_mem _ hm₁ hm₂),
      smoothAverageFun_eq_quotAvgAux ρ hρ K hK M hm₁,
      smoothAverageFun_eq_quotAvgAux ρ hρ K hK M hm₂]
    let _ : Invertible (Fintype.card (K.toSubgroup ⧸ M) : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact congrArg Subtype.val
      ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) M).averageMap.map_add
        ⟨v₁, hm₁⟩ ⟨v₂, hm₂⟩)
  map_smul' c v := by
    classical
    obtain ⟨N, _, hN, hv⟩ := exists_open_normal_fixing ρ hρ K hK v
    have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hN
    let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite _
    simp only [RingHom.id_apply]
    rw [smoothAverageFun_eq_quotAvgAux ρ hρ K hK N (Submodule.smul_mem _ c hv),
      smoothAverageFun_eq_quotAvgAux ρ hρ K hK N hv]
    let _ : Invertible (Fintype.card (K.toSubgroup ⧸ N) : k) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    exact congrArg Subtype.val
      ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N).averageMap.map_smul c ⟨v, hv⟩)

/-- Explicit coset-sum formula for `smoothAverage` over any normal subgroup `N` of `K.toSubgroup`
with finite quotient fixing `v`. -/
theorem smoothAverage_eq_of_fintype_quotient (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (N : Subgroup K.toSubgroup) [N.Normal] [Fintype (K.toSubgroup ⧸ N)]
    {v : V} (hv : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) :
    smoothAverage ρ hρ K hK v =
      (Fintype.card (K.toSubgroup ⧸ N) : k)⁻¹ •
        ∑ q : K.toSubgroup ⧸ N,
          ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N q ⟨v, hv⟩ :
            invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V) := by
  change smoothAverageFun ρ hρ K hK v = _
  rw [smoothAverageFun_eq_quotAvgAux ρ hρ K hK N hv]
  let _ : Invertible (Fintype.card (K.toSubgroup ⧸ N) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have havg := congrArg
    (invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)).subtype
    (averageMap_apply_aux (quotientToInvariants (ρ.comp K.toSubgroup.subtype) N) ⟨v, hv⟩)
  simpa only [quotAvgAux, Submodule.coe_subtype, map_smul, map_sum, invOf_eq_inv] using havg

/-- For any open normal subgroup `N` of `K.toSubgroup` fixing `v`, `smoothAverage` equals the
normalized finite coset average over `K.toSubgroup ⧸ N`. -/
theorem smoothAverage_eq_of_open_normal (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (N : Subgroup K.toSubgroup) [N.Normal] (hN : IsOpen (N : Set K.toSubgroup))
    {v : V} (hv : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) :
    smoothAverage ρ hρ K hK v =
      (N.index : k)⁻¹ •
        ∑ᶠ q : K.toSubgroup ⧸ N,
          ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N q ⟨v, hv⟩ :
            invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V) := by
  have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hN
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite (K.toSubgroup ⧸ N)
  rw [smoothAverage_eq_of_fintype_quotient ρ hρ K hK N hv, finsum_eq_sum_of_fintype,
    N.index_eq_card, Nat.card_eq_fintype_card]

/-- The image of any vector under `smoothAverage` is fixed by `K`. -/
theorem smoothAverage_mem_invariants (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) :
    smoothAverage ρ hρ K hK v ∈ invariants (ρ.comp K.toSubgroup.subtype) := by
  classical
  obtain ⟨N, _, hNopen, hv⟩ := exists_open_normal_fixing ρ hρ K hK v
  have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hNopen
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite _
  let _ : Invertible (Fintype.card (K.toSubgroup ⧸ N) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  intro x
  change ρ x.val (smoothAverageFun ρ hρ K hK v) = smoothAverageFun ρ hρ K hK v
  rw [smoothAverageFun_eq_quotAvgAux ρ hρ K hK N hv]
  exact congrArg Subtype.val
    ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N).averageMap_invariant ⟨v, hv⟩
      (x : K.toSubgroup ⧸ N))

/-- Every element of `K` fixes `smoothAverage ρ hρ K hK v`. -/
@[grind =]
theorem ρ_apply_smoothAverage (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {x : G} (hx : x ∈ K) (v : V) :
    ρ x (smoothAverage ρ hρ K hK v) = smoothAverage ρ hρ K hK v :=
  smoothAverage_mem_invariants ρ hρ K hK v ⟨x, hx⟩

/-- `smoothAverage` is invariant under pre-action by elements of `K`. -/
@[grind =]
theorem smoothAverage_ρ_apply (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {x : G} (hx : x ∈ K) (v : V) :
    smoothAverage ρ hρ K hK (ρ x v) = smoothAverage ρ hρ K hK v := by
  classical
  obtain ⟨N, hNnorm, hNopen, hv⟩ := exists_open_normal_fixing ρ hρ K hK v
  have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hNopen
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite _
  let xK : K.toSubgroup := ⟨x, hx⟩
  have hxinv : ρ x v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype) := by
    intro n
    have hconj : xK⁻¹ * n.val * xK ∈ N := hNnorm.conj_mem' n.val n.property xK
    calc
      ρ n.val.val (ρ x v) = ρ (n.val.val * x) v := by rw [map_mul, mul_apply_eq_comp]
      _ = ρ (x * (x⁻¹ * n.val.val * x)) v := by group
      _ = ρ x (ρ (xK⁻¹ * n.val * xK).val v) := by rw [map_mul, mul_apply_eq_comp]; rfl
      _ = ρ x v := congrArg (ρ x) (hv ⟨xK⁻¹ * n.val * xK, hconj⟩)
  rw [smoothAverage_eq_of_fintype_quotient ρ hρ K hK N hxinv,
    smoothAverage_eq_of_fintype_quotient ρ hρ K hK N hv]
  congr 1
  let σN := quotientToInvariants (ρ.comp K.toSubgroup.subtype) N
  have hshift : ∀ q : K.toSubgroup ⧸ N,
      ((σN q ⟨ρ x v, hxinv⟩ :
        invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V) =
      ((σN (q * (xK : K.toSubgroup ⧸ N)) ⟨v, hv⟩ :
        invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V) := by
    intro q
    induction q using QuotientGroup.induction_on with | H y => ?_
    change ρ y.val (ρ x v) = ρ (y * xK).val v
    rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
  rw [Finset.sum_congr rfl fun q _ ↦ hshift q]
  exact Fintype.sum_bijective (· * (xK : K.toSubgroup ⧸ N))
    (Group.mulRight_bijective (xK : K.toSubgroup ⧸ N)) _ _ fun _ ↦ rfl

/-- `smoothAverage` acts as the identity on `K`-invariant vectors. -/
theorem smoothAverage_eq_self_of_mem (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {v : V} (hv : v ∈ invariants (ρ.comp K.toSubgroup.subtype)) :
    smoothAverage ρ hρ K hK v = v := by
  classical
  let N : Subgroup K.toSubgroup := ⊤
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite _
  have hvN : v ∈ invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype) :=
    fun n ↦ hv n.val
  rw [smoothAverage_eq_of_fintype_quotient ρ hρ K hK N hvN]
  have hfix : ∀ q : K.toSubgroup ⧸ N,
      ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N q ⟨v, hvN⟩ :
        invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V) = v := by
    intro q
    induction q using QuotientGroup.induction_on with | H y => ?_
    exact hv y
  have hne : (Fintype.card (K.toSubgroup ⧸ N) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [hfix, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Idempotence of `Representation.smoothAverage` on vectors. -/
@[simp, grind =]
theorem smoothAverage_idem (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) :
    smoothAverage ρ hρ K hK (smoothAverage ρ hρ K hK v) = smoothAverage ρ hρ K hK v :=
  smoothAverage_eq_self_of_mem ρ hρ K hK (smoothAverage_mem_invariants ρ hρ K hK v)

/-- Composition idempotence of `Representation.smoothAverage` as a linear endomorphism. -/
@[simp, grind =]
theorem smoothAverage_comp_self (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    (smoothAverage ρ hρ K hK).comp (smoothAverage ρ hρ K hK) = smoothAverage ρ hρ K hK :=
  LinearMap.ext (smoothAverage_idem ρ hρ K hK)

/-- A vector is fixed by `smoothAverage` if and only if it belongs to `V^K`. -/
@[simp]
theorem smoothAverage_eq_self_iff (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {v : V} :
    smoothAverage ρ hρ K hK v = v ↔ v ∈ invariants (ρ.comp K.toSubgroup.subtype) :=
  ⟨fun h ↦ h ▸ smoothAverage_mem_invariants ρ hρ K hK v,
    smoothAverage_eq_self_of_mem ρ hρ K hK⟩

/-- The range of `Representation.smoothAverage` is the `K`-invariant submodule `V^K`. -/
@[simp]
theorem range_smoothAverage (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    LinearMap.range (smoothAverage ρ hρ K hK) = invariants (ρ.comp K.toSubgroup.subtype) := by
  refine le_antisymm ?_ fun v hv ↦ ⟨v, smoothAverage_eq_self_of_mem ρ hρ K hK hv⟩
  rintro _ ⟨v, rfl⟩
  exact smoothAverage_mem_invariants ρ hρ K hK v

/-- The `K`-invariant submodule and the kernel of `smoothAverage` are complementary submodules. -/
theorem isCompl_invariants_ker_smoothAverage (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    IsCompl (invariants (ρ.comp K.toSubgroup.subtype))
      (LinearMap.ker (smoothAverage ρ hρ K hK)) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro v ⟨hv₁, hv₂⟩
    rw [Submodule.mem_bot, ← smoothAverage_eq_self_of_mem ρ hρ K hK hv₁]
    exact hv₂
  · rw [eq_top_iff]
    intro v _
    have hmem : v - smoothAverage ρ hρ K hK v ∈ LinearMap.ker (smoothAverage ρ hρ K hK) := by
      rw [LinearMap.mem_ker, map_sub, smoothAverage_idem, sub_self]
    simpa only [add_sub_cancel] using
      Submodule.add_mem_sup (smoothAverage_mem_invariants ρ hρ K hK v) hmem

/-- Every vector differs from its `K`-average by an element of the `K`-coinvariant kernel. -/
theorem smoothAverage_sub_self_mem_coinvariantsKer (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) :
    smoothAverage ρ hρ K hK v - v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  classical
  obtain ⟨N, _, hNopen, hv⟩ := exists_open_normal_fixing ρ hρ K hK v
  have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hNopen
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite _
  have hrep : ∀ q : K.toSubgroup ⧸ N,
      ((quotientToInvariants (ρ.comp K.toSubgroup.subtype) N q ⟨v, hv⟩ :
        invariants ((ρ.comp K.toSubgroup.subtype).comp N.subtype)) : V) =
      (ρ.comp K.toSubgroup.subtype) (Quotient.out q) v := by
    intro q
    conv_lhs => rw [← Quotient.out_eq q]
    rfl
  have hne : (Fintype.card (K.toSubgroup ⧸ N) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdiff :
      smoothAverage ρ hρ K hK v - v =
        (Fintype.card (K.toSubgroup ⧸ N) : k)⁻¹ •
          ∑ q : K.toSubgroup ⧸ N,
            ((ρ.comp K.toSubgroup.subtype) (Quotient.out q) v - v) := by
    rw [smoothAverage_eq_of_fintype_quotient ρ hρ K hK N hv]
    simp_rw [hrep, Finset.sum_sub_distrib, smul_sub]
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [hdiff]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ ↦
    Coinvariants.sub_mem_ker (Quotient.out q) v)

/-- Any vector annihilated by `smoothAverage` belongs to the `K`-coinvariant kernel. -/
theorem mem_coinvariantsKer_of_smoothAverage_eq_zero (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {v : V}
    (hv : smoothAverage ρ hρ K hK v = 0) :
    v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  have hsub := smoothAverage_sub_self_mem_coinvariantsKer ρ hρ K hK v
  rw [hv, zero_sub] at hsub
  simpa only [neg_neg] using Submodule.neg_mem _ hsub

/-- The kernel of `Representation.smoothAverage` coincides with the `K`-coinvariant kernel. -/
@[simp]
theorem ker_smoothAverage (ρ : Representation k G V) (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    LinearMap.ker (smoothAverage ρ hρ K hK) =
      Coinvariants.ker (ρ.comp K.toSubgroup.subtype) := by
  refine le_antisymm (fun v hv ↦ mem_coinvariantsKer_of_smoothAverage_eq_zero ρ hρ K hK hv) ?_
  rw [Coinvariants.ker, Submodule.span_le]
  rintro _ ⟨⟨x, w⟩, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
  exact sub_eq_zero.mpr (smoothAverage_ρ_apply ρ hρ K hK x.property w)

/-- Any `k`-linear map between smooth representations that intertwines the `K`-actions commutes
with `smoothAverage`. -/
theorem _root_.LinearMap.map_smoothAverage_of_comm {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (f : V →ₗ[k] W) (hρ : ρ.IsSmooth) (hσ : σ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hf : ∀ x ∈ K, ∀ v : V, f (ρ x v) = σ x (f v)) (v : V) :
    f (smoothAverage ρ hρ K hK v) = smoothAverage σ hσ K hK (f v) := by
  classical
  obtain ⟨N, _, hNopen, hv⟩ := exists_open_normal_fixing ρ hρ K hK v
  have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hNopen
  let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite _
  have hfv : f v ∈ invariants ((σ.comp K.toSubgroup.subtype).comp N.subtype) := by
    intro n
    change σ n.val.val (f v) = f v
    rw [← hf n.val.val n.val.property v]
    exact congrArg f (hv n)
  rw [smoothAverage_eq_of_fintype_quotient ρ hρ K hK N hv,
    smoothAverage_eq_of_fintype_quotient σ hσ K hK N hfv, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using QuotientGroup.induction_on with | H x => ?_
  exact hf x.val x.property v

/-- Every `G`-equivariant linear map between smooth representations commutes with
`smoothAverage`. -/
theorem IntertwiningMap.map_smoothAverage {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) (hρ : ρ.IsSmooth) (hσ : σ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (v : V) :
    f (smoothAverage ρ hρ K hK v) = smoothAverage σ hσ K hK (f v) :=
  f.toLinearMap.map_smoothAverage_of_comm hρ hσ K hK
    (fun x _ w ↦ IntertwiningMap.isIntertwining _ _ f x w) v

/-! ### Exactness of `K`-invariants and subquotient admissibility -/

/-- Restricting a surjective `G`-equivariant map from a smooth representation to `K`-invariants of
a compact open subgroup `K` preserves surjectivity. -/
theorem invariants_surjective_of_surjective {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (g : IntertwiningMap ρ σ) (hρ : ρ.IsSmooth) (hg : Function.Surjective g)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Function.Surjective (g.res K.toSubgroup.subtype).invariantsMap := by
  have : ρ.IsSmooth := hρ
  have hσ : σ.IsSmooth := IsSmooth.of_surjective g hg
  intro w
  obtain ⟨v₀, hv₀⟩ := hg w.val
  refine ⟨⟨smoothAverage ρ hρ K hK v₀, smoothAverage_mem_invariants ρ hρ K hK v₀⟩, Subtype.ext ?_⟩
  rw [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res]
  calc
    g (smoothAverage ρ hρ K hK v₀) = smoothAverage σ hσ K hK (g v₀) :=
      g.map_smoothAverage hρ hσ K hK v₀
    _ = smoothAverage σ hσ K hK w.val := by rw [hv₀]
    _ = w.val := smoothAverage_eq_self_of_mem σ hσ K hK w.property

/-- Restricting an exact pair of `G`-equivariant maps out of a smooth representation to
`K`-invariants of a compact open subgroup `K` preserves exactness. -/
theorem invariants_exact_of_exact {U₁ U₂ : Type*} [AddCommGroup U₁] [Module k U₁]
    [AddCommGroup U₂] [Module k U₂]
    {ρ₁ : Representation k G U₁} {ρ₂ : Representation k G V} {ρ₃ : Representation k G U₂}
    (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃)
    (hρ₁ : ρ₁.IsSmooth) (hfg : Function.Exact f g)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    Function.Exact (f.res K.toSubgroup.subtype).invariantsMap
      (g.res K.toSubgroup.subtype).invariantsMap := by
  intro v
  rw [Subtype.ext_iff, IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res,
    ZeroMemClass.coe_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨u₀, hu₀⟩ := (hfg v.val).mp h
    refine ⟨⟨smoothAverage ρ₁ hρ₁ K hK u₀, smoothAverage_mem_invariants ρ₁ hρ₁ K hK u₀⟩,
      Subtype.ext ?_⟩
    rw [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res, Subtype.coe_mk]
    classical
    obtain ⟨N, _, hNopen, huN⟩ := exists_open_normal_fixing ρ₁ hρ₁ K hK u₀
    have : N.FiniteIndex := finiteIndex_of_isOpen_subgroup hK N hNopen
    let _ : Fintype (K.toSubgroup ⧸ N) := Fintype.ofFinite _
    rw [smoothAverage_eq_of_fintype_quotient ρ₁ hρ₁ K hK N huN, map_smul, map_sum]
    have hterm : ∀ q : K.toSubgroup ⧸ N,
        f ((quotientToInvariants (ρ₁.comp K.toSubgroup.subtype) N q ⟨u₀, huN⟩ :
          invariants ((ρ₁.comp K.toSubgroup.subtype).comp N.subtype)) : U₁) = v.val := by
      intro q
      induction q using QuotientGroup.induction_on with | H x => ?_
      change f (ρ₁ x.val u₀) = v.val
      rw [IntertwiningMap.isIntertwining _ _ f, hu₀]
      exact v.property x
    have hne : (Fintype.card (K.toSubgroup ⧸ N) : k) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rintro ⟨u, hu⟩
    have hu' : f u.val = v.val := by
      simpa only [Subtype.ext_iff, IntertwiningMap.coe_invariantsMap_apply,
        IntertwiningMap.coe_res] using hu
    exact (hfg v.val).mpr ⟨u.val, hu'⟩

/-- In a short exact sequence `0 → V₁ → V₂ → V₃ → 0` of `G`-equivariant linear maps with smooth
middle term `V₂` over a field of characteristic zero, `V₂` is admissible if and only if both `V₁`
and `V₃` are admissible. -/
theorem isAdmissible_iff_of_shortExact
    {V₁ V₂ V₃ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup V₃] [Module k V₃]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂} {ρ₃ : Representation k G V₃}
    (hρ₂ : ρ₂.IsSmooth) (f : IntertwiningMap ρ₁ ρ₂) (g : IntertwiningMap ρ₂ ρ₃)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    ρ₂.IsAdmissible ↔ ρ₁.IsAdmissible ∧ ρ₃.IsAdmissible := by
  have : ρ₂.IsSmooth := hρ₂
  have hρ₁ : ρ₁.IsSmooth := IsSmooth.of_injective f hf
  have hρ₃ : ρ₃.IsSmooth := IsSmooth.of_surjective g hg
  refine ⟨fun hadm₂ ↦
    ⟨isAdmissible_iff.mpr ⟨hρ₁, fun K hK ↦ ?_⟩, isAdmissible_iff.mpr ⟨hρ₃, fun K hK ↦ ?_⟩⟩, ?_⟩
  · have : Module.Finite k (invariants (ρ₂.comp K.toSubgroup.subtype)) :=
      hadm₂.finite_invariants K hK
    have hinj : Function.Injective (f.res K.toSubgroup.subtype).invariantsMap := by
      intro u₁ u₂ h
      have hval := congrArg Subtype.val h
      simp only [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res] at hval
      exact Subtype.ext (hf hval)
    exact Module.Finite.of_injective (f.res K.toSubgroup.subtype).invariantsMap hinj
  · have : Module.Finite k (invariants (ρ₂.comp K.toSubgroup.subtype)) :=
      hadm₂.finite_invariants K hK
    exact Module.Finite.of_surjective (g.res K.toSubgroup.subtype).invariantsMap
      (invariants_surjective_of_surjective g hρ₂ hg K hK)
  · rintro ⟨hadm₁, hadm₃⟩
    refine isAdmissible_iff.mpr ⟨hρ₂, fun K hK ↦ ?_⟩
    have : Module.Finite k (invariants (ρ₁.comp K.toSubgroup.subtype)) :=
      hadm₁.finite_invariants K hK
    have : Module.Finite k (invariants (ρ₃.comp K.toSubgroup.subtype)) :=
      hadm₃.finite_invariants K hK
    exact Module.Finite.of_exact
      (invariants_exact_of_exact f g hρ₁ hfg K hK)
      (invariants_surjective_of_surjective g hρ₂ hg K hK)

end SmoothAverage

end Representation
