module

public import PaperLib.Algebra.Quandle.Subrack

/-!
# Strong Complementation of Subracks, Inverse Limits, and Profinite Quandles

This module develops the general theory of strongly complemented subracks and subquandles, relative
strong complementation, finite descending chains of strong complements, inverse systems and inverse
limits of quandles, and profinite quandles, together with two canonical open conjectures on
subquandle lattice complementation.

## Main declarations
- `Subrack.IsStronglyComplemented`, `Subrack.IsStronglyComplemented.strongCompl`,
  `Subrack.IsStronglyComplemented.isCompl_strongCompl`,
  `Subrack.IsStronglyComplemented.isComplemented`: strong complementation of a subrack (its
  set-theoretic complement is a subrack), canonical strong complement subrack, and induced lattice
  complementation in `Subrack R`.
- `Subrack.IsStronglyComplementedIn`, `Subrack.IsStronglyComplemented.isStronglyComplementedIn`,
  `Subrack.isStronglyComplemented_of_map_subtype`, `Subrack.isStronglyComplementedIn_top_iff`:
  relative strong complementation of one subrack inside another and downward inheritance.
- `Subrack.IsStronglyComplementedChain`,
  `Subrack.isComplemented_of_isStronglyComplementedChain_zero`,
  `Subrack.isComplemented_of_isStronglyComplementedChain_one`,
  `Quandle.StronglyComplementedChainConjecture`: finite descending chains of relative strong
  complements, base cases of length `0` and `1`, and the open finite-chain complementation
  conjecture.
- `Quandle.IsInverseSystem`, `Quandle.inverseLimitSubquandle`,
  `Quandle.InverseLimit`, `Quandle.inverseLimitProj`, `Quandle.inverseLimitLift`,
  `Quandle.inverseLimitLiftEquiv`, `Quandle.isInvolutory_inverseLimit`,
  `Quandle.isTrivial_inverseLimit`, `Quandle.isInverseSystem_const`,
  `Quandle.constPUnitInverseLimitEquiv`: inverse systems of quandles over preordered index
  sets, coordinatewise inverse limits, universal cone property, and stability of involutory and
  trivial quandles.
- `Quandle.IsProfinite`, `Quandle.IsProfinite.of_equiv`, `Quandle.isProfinite_congr`,
  `Quandle.isProfinite_of_finite`, `Quandle.isProfinite_inverseLimit`,
  `Quandle.isProfinite_iff_nonempty_index`, `Quandle.ProfiniteComplementedConjecture`: profinite
  quandles as directed inverse limits of finite quandles and the open conjecture that every
  profinite quandle has a complemented subquandle lattice.

All results are proved under standard Lean axioms.

## References

* K. J. Amsberry, J. A. Bergquist, T. A. Horstkamp, M. H. Lee, D. N. Yetter, *Complementation of
  Subquandles*, arXiv:2304.09747 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Quandles

universe u v w

namespace Subrack

section StrongComplementation

variable {R : Type*} [Rack R]

/-- A subrack `U : Subrack R` is strongly complemented if its set-theoretic complement
`(U : Set R)ᶜ` is the underlying set of a subrack of `R`. -/
def IsStronglyComplemented (U : Subrack R) : Prop :=
  ∃ V : Subrack R, (V : Set R) = (U : Set R)ᶜ

/-- Definitional unfolding of `Subrack.IsStronglyComplemented`. -/
theorem isStronglyComplemented_def (U : Subrack R) :
    U.IsStronglyComplemented = ∃ V : Subrack R, (V : Set R) = (U : Set R)ᶜ := by
  rfl

/-- Existential characterization of `Subrack.IsStronglyComplemented`. -/
theorem isStronglyComplemented_iff_exists {U : Subrack R} :
    U.IsStronglyComplemented ↔ ∃ V : Subrack R, (V : Set R) = (U : Set R)ᶜ := by
  rfl

/-- Elementwise characterization of `Subrack.IsStronglyComplemented` via closure of `(U : Set R)ᶜ`
under both `◃` and `◃⁻¹`. -/
theorem isStronglyComplemented_iff {U : Subrack R} :
    U.IsStronglyComplemented ↔
      (∀ ⦃x y : R⦄, x ∉ U → y ∉ U → x ◃ y ∉ U) ∧
        (∀ ⦃x y : R⦄, x ∉ U → y ∉ U → x ◃⁻¹ y ∉ U) := by
  refine ⟨fun ⟨V, hV⟩ ↦ ?_,
    fun ⟨hact, hinv⟩ ↦ ⟨⟨⟨(U : Set R)ᶜ, fun {x y} hx hy ↦ hact hx hy⟩,
      fun {x y} hx hy ↦ hinv hx hy⟩, rfl⟩⟩
  have hmem : ∀ z : R, z ∈ V ↔ z ∉ U := fun z ↦ by
    change z ∈ (V : Set R) ↔ z ∈ (U : Set R)ᶜ
    rw [hV]
  exact ⟨fun x y hx hy ↦ (hmem _).mp (V.act_mem ((hmem x).mpr hx) ((hmem y).mpr hy)),
    fun x y hx hy ↦ (hmem _).mp (V.invAct_mem ((hmem x).mpr hx) ((hmem y).mpr hy))⟩

/-- Canonical set-theoretic complement subrack `(U : Set R)ᶜ` of a strongly complemented subrack
`U : Subrack R`. -/
def IsStronglyComplemented.strongCompl {U : Subrack R}
    (h : U.IsStronglyComplemented) : Subrack R where
  carrier := (U : Set R)ᶜ
  act_mem' := fun hx hy ↦ (isStronglyComplemented_iff.mp h).1 hx hy
  invAct_mem' := fun hx hy ↦ (isStronglyComplemented_iff.mp h).2 hx hy

/-- The underlying set of `h.strongCompl` is `(U : Set R)ᶜ`. -/
@[simp]
theorem coe_strongCompl {U : Subrack R} (h : U.IsStronglyComplemented) :
    ((h.strongCompl : Subrack R) : Set R) = (U : Set R)ᶜ := by
  rfl

/-- Membership in `h.strongCompl` is non-membership in `U`. -/
@[simp, grind =]
theorem mem_strongCompl {U : Subrack R} (h : U.IsStronglyComplemented) {x : R} :
    x ∈ h.strongCompl ↔ x ∉ U := by
  rfl

/-- Uniqueness characterization of `h.strongCompl` by its underlying set `(U : Set R)ᶜ`. -/
theorem eq_strongCompl_iff {U V : Subrack R} (h : U.IsStronglyComplemented) :
    V = h.strongCompl ↔ (V : Set R) = (U : Set R)ᶜ := by
  exact ⟨fun hV ↦ hV ▸ rfl, fun hV ↦ SetLike.coe_injective hV⟩

/-- The strong complement `h.strongCompl` is itself strongly complemented, with complement `U`. -/
theorem IsStronglyComplemented.isStronglyComplemented_strongCompl {U : Subrack R}
    (h : U.IsStronglyComplemented) : h.strongCompl.IsStronglyComplemented :=
  ⟨U, (compl_compl (U : Set R)).symm⟩

/-- Taking the strong complement twice recovers the original subrack `U`. -/
@[simp]
theorem strongCompl_strongCompl {U : Subrack R} (h : U.IsStronglyComplemented) :
    h.isStronglyComplemented_strongCompl.strongCompl = U := by
  ext x
  simp

/-- The empty subrack `⊥` is strongly complemented. -/
theorem isStronglyComplemented_bot : (⊥ : Subrack R).IsStronglyComplemented :=
  ⟨⊤, by simp⟩

/-- The whole subrack `⊤` is strongly complemented. -/
theorem isStronglyComplemented_top : (⊤ : Subrack R).IsStronglyComplemented :=
  ⟨⊥, by simp⟩

/-- A strongly complemented subrack `U` and its strong complement `h.strongCompl` are lattice
complements (`IsCompl U h.strongCompl`) in `Subrack R`. -/
theorem IsStronglyComplemented.isCompl_strongCompl {U : Subrack R}
    (h : U.IsStronglyComplemented) : IsCompl U h.strongCompl := by
  refine ⟨disjoint_iff.mpr (by ext x; simp), codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  by_cases hx : x ∈ U
  · exact (le_iff_mem_imp_mem.mp (le_sup_left : U ≤ U ⊔ h.strongCompl)) hx
  · exact (le_iff_mem_imp_mem.mp (le_sup_right : h.strongCompl ≤ U ⊔ h.strongCompl))
      ((mem_strongCompl h).mpr hx)

/-- Every strongly complemented subrack is complemented in the subrack lattice `Subrack R`. -/
theorem IsStronglyComplemented.isComplemented {U : Subrack R}
    (h : U.IsStronglyComplemented) : IsComplemented U :=
  ⟨h.strongCompl, h.isCompl_strongCompl⟩

end StrongComplementation

section RelativeStrongComplementation

variable {R : Type*} [Rack R]

/-- A subrack `U : Subrack R` is strongly complemented in `V : Subrack R` if `U ≤ V` and the
pullback `U.comap V.subtype` is strongly complemented in the rack `V`. -/
def IsStronglyComplementedIn (U V : Subrack R) : Prop :=
  U ≤ V ∧ (U.comap V.subtype).IsStronglyComplemented

/-- Definitional unfolding of `Subrack.IsStronglyComplementedIn`. -/
theorem isStronglyComplementedIn_def (U V : Subrack R) :
    U.IsStronglyComplementedIn V = (U ≤ V ∧ (U.comap V.subtype).IsStronglyComplemented) := by
  rfl

/-- If `U` is strongly complemented in `V`, then `U ≤ V`. -/
theorem IsStronglyComplementedIn.le {U V : Subrack R} (h : U.IsStronglyComplementedIn V) :
    U ≤ V :=
  h.1

/-- Ambient characterization of `U.IsStronglyComplementedIn V`: `U ≤ V` and `(V : Set R) \
(U : Set R)` is the underlying set of a subrack of `R`. -/
theorem isStronglyComplementedIn_iff {U V : Subrack R} :
    U.IsStronglyComplementedIn V ↔
      U ≤ V ∧ ∃ W : Subrack R, (W : Set R) = (V : Set R) \ (U : Set R) := by
  refine ⟨fun ⟨hUV, W', hW'⟩ ↦ ⟨hUV, W'.map V.subtype, ?_⟩,
    fun ⟨hUV, W, hW⟩ ↦ ⟨hUV, W.comap V.subtype, ?_⟩⟩
  · ext x
    simp only [SetLike.mem_coe, mem_map, subtype_apply, Set.mem_sdiff]
    refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨y.property, ?_⟩, fun ⟨hxV, hxU⟩ ↦ ⟨⟨x, hxV⟩, ?_, rfl⟩⟩
    · have hy' : y ∈ (W' : Set V) := hy
      rwa [hW'] at hy'
    · change (⟨x, hxV⟩ : V) ∈ (W' : Set V)
      rwa [hW']
  · ext y
    change (y : R) ∈ (W : Set R) ↔ y ∉ U.comap V.subtype
    rw [hW, Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, mem_comap, subtype_apply]
    exact ⟨fun ⟨_, hyU⟩ ↦ hyU, fun hyU ↦ ⟨y.property, hyU⟩⟩

/-- Downward inheritance of strong complementation: if `U ≤ V` and `U` is strongly complemented in
`R`, then `U` is strongly complemented in `V`. -/
theorem IsStronglyComplemented.isStronglyComplementedIn {U V : Subrack R}
    (h : U ≤ V) (hU : U.IsStronglyComplemented) : U.IsStronglyComplementedIn V :=
  isStronglyComplementedIn_iff.mpr ⟨h, V ⊓ hU.strongCompl, rfl⟩

/-- Subtype form of downward inheritance: for `V : Subrack R` and `U : Subrack V`, if
`U.map V.subtype` is strongly complemented in `R`, then `U` is strongly complemented in `V`. -/
theorem isStronglyComplemented_of_map_subtype {V : Subrack R} {U : Subrack V}
    (hU : (U.map V.subtype).IsStronglyComplemented) : U.IsStronglyComplemented := by
  have hrel := hU.isStronglyComplementedIn (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  have hcomap : (U.map V.subtype).comap V.subtype = U := by
    ext y
    simp only [mem_comap, mem_map, subtype_apply]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ Subtype.ext hxy ▸ hx, fun hy ↦ ⟨y, hy, rfl⟩⟩
  simpa only [hcomap] using hrel.2

/-- Strong complementation in `⊤` coincides with ambient strong complementation. -/
@[simp]
theorem isStronglyComplementedIn_top_iff {U : Subrack R} :
    U.IsStronglyComplementedIn ⊤ ↔ U.IsStronglyComplemented := by
  rw [isStronglyComplementedIn_iff, IsStronglyComplemented]
  simp only [le_top, coe_top, true_and, ← Set.compl_eq_univ_sdiff]

end RelativeStrongComplementation

section Chains

variable {R : Type*} [Rack R]

/-- A descending chain `c : Fin (n + 1) → Subrack R` of `n` relative strong-complementation links
in `R`, satisfying `c 0 = ⊤` and `(c i.succ).IsStronglyComplementedIn (c i.castSucc)` for every
`i : Fin n`. -/
def IsStronglyComplementedChain {n : ℕ} (c : Fin (n + 1) → Subrack R) : Prop :=
  c 0 = ⊤ ∧ ∀ i : Fin n, (c i.succ).IsStronglyComplementedIn (c i.castSucc)

/-- Definitional unfolding of `Subrack.IsStronglyComplementedChain`. -/
theorem isStronglyComplementedChain_def {n : ℕ} (c : Fin (n + 1) → Subrack R) :
    IsStronglyComplementedChain c =
      (c 0 = ⊤ ∧ ∀ i : Fin n, (c i.succ).IsStronglyComplementedIn (c i.castSucc)) := by
  rfl

/-- Characterization of `Subrack.IsStronglyComplementedChain`. -/
theorem isStronglyComplementedChain_iff {n : ℕ} {c : Fin (n + 1) → Subrack R} :
    IsStronglyComplementedChain c ↔
      c 0 = ⊤ ∧ ∀ i : Fin n, (c i.succ).IsStronglyComplementedIn (c i.castSucc) := by
  rfl

/-- Zero-link base case (`c 0 = ⊤`) of strong-complementation chain complementation. -/
theorem isComplemented_of_isStronglyComplementedChain_zero
    {c : Fin 1 → Subrack R} (hc : IsStronglyComplementedChain c) :
    IsComplemented (c (Fin.last 0)) := by
  change IsComplemented (c 0)
  rw [hc.1]
  exact isStronglyComplemented_top.isComplemented

/-- One-link base case of strong-complementation chain complementation. -/
theorem isComplemented_of_isStronglyComplementedChain_one
    {c : Fin 2 → Subrack R} (hc : IsStronglyComplementedChain c) :
    IsComplemented (c (Fin.last 1)) := by
  have h1 : (c 1).IsStronglyComplementedIn (c 0) := hc.2 0
  rw [hc.1, isStronglyComplementedIn_top_iff] at h1
  exact h1.isComplemented

end Chains

end Subrack

namespace Quandle

/-- Open conjecture on finite chains of relative strong complements: for every quandle `Q`, every
`n : ℕ`, and every descending strong-complementation chain `c : Fin (n + 1) → Subquandle Q`, the
terminal subquandle `c (Fin.last n)` is complemented in `Subquandle Q`. -/
def StronglyComplementedChainConjecture : Prop :=
  ∀ (Q : Type u) [Quandle Q] (n : ℕ) (c : Fin (n + 1) → Subquandle Q),
    Subrack.IsStronglyComplementedChain c → IsComplemented (c (Fin.last n))

/-- Definitional unfolding of `Quandle.StronglyComplementedChainConjecture`. -/
theorem stronglyComplementedChainConjecture_def :
    StronglyComplementedChainConjecture.{u} =
      ∀ (Q : Type u) [Quandle Q] (n : ℕ) (c : Fin (n + 1) → Subquandle Q),
        Subrack.IsStronglyComplementedChain c → IsComplemented (c (Fin.last n)) := by
  rfl

/-- Equivalence characterization of `Quandle.StronglyComplementedChainConjecture`. -/
theorem stronglyComplementedChainConjecture_iff :
    StronglyComplementedChainConjecture.{u} ↔
      ∀ (Q : Type u) [Quandle Q] (n : ℕ) (c : Fin (n + 1) → Subquandle Q),
        Subrack.IsStronglyComplementedChain c → IsComplemented (c (Fin.last n)) := by
  rfl

section InverseSystems

/-- An inverse system of quandles over a preordered index type `ι` is an indexed family of quandles
`Q : ι → Type v` equipped with bonding quandle homomorphisms `f hij : Q j →◃ Q i` for `i ≤ j`
respecting reflexivity and transitivity. -/
@[expose]
def IsInverseSystem {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) : Prop :=
  (∀ i : ι, f (le_refl i) = ShelfHom.id (Q i)) ∧
    ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k), f (le_trans hij hjk) = (f hij).comp (f hjk)

/-- Definitional unfolding of `Quandle.IsInverseSystem`. -/
theorem isInverseSystem_def {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) :
    IsInverseSystem Q f =
      ((∀ i : ι, f (le_refl i) = ShelfHom.id (Q i)) ∧
        ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k),
          f (le_trans hij hjk) = (f hij).comp (f hjk)) :=
  rfl

/-- Characterization of `Quandle.IsInverseSystem` via identity and composition laws. -/
theorem isInverseSystem_iff {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} :
    IsInverseSystem Q f ↔
      (∀ i : ι, f (le_refl i) = ShelfHom.id (Q i)) ∧
        ∀ ⦃i j k : ι⦄ (hij : i ≤ j) (hjk : j ≤ k),
          f (le_trans hij hjk) = (f hij).comp (f hjk) :=
  Iff.rfl

/-- Reflexivity law `f (le_refl i) = ShelfHom.id (Q i)` for an inverse system of quandles. -/
theorem IsInverseSystem.map_id {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (h : IsInverseSystem Q f) (i : ι) :
    f (le_refl i) = ShelfHom.id (Q i) :=
  h.1 i

/-- Functoriality law `f (le_trans hij hjk) = (f hij).comp (f hjk)` for an inverse system of
quandles. -/
theorem IsInverseSystem.map_comp {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (h : IsInverseSystem Q f) {i j k : ι}
    (hij : i ≤ j) (hjk : j ≤ k) :
    f (le_trans hij hjk) = (f hij).comp (f hjk) :=
  h.2 hij hjk

/-- `f (le_refl i)` simplifies to `ShelfHom.id (Q i)`. -/
theorem IsInverseSystem.map_refl {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (h : IsInverseSystem Q f) (i : ι) :
    f (le_refl i) = ShelfHom.id (Q i) :=
  h.1 i

/-- Evaluating `f (le_refl i)` on `x` yields `x`. -/
theorem IsInverseSystem.map_refl_apply {ι : Type u} [Preorder ι] {Q : ι → Type v}
    [∀ i, Quandle (Q i)] {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (h : IsInverseSystem Q f)
    (i : ι) (x : Q i) : f (le_refl i) x = x := by
  rw [h.map_refl i, ShelfHom.id_apply]

/-- Iterated bonding maps compose into a single bonding map along `le_trans`. -/
theorem IsInverseSystem.map_map {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (h : IsInverseSystem Q f) {i j k : ι}
    (hij : i ≤ j) (hjk : j ≤ k) (x : Q k) :
    f hij (f hjk x) = f (le_trans hij hjk) x := by
  rw [h.map_comp hij hjk, ShelfHom.comp_apply]

/-- The inverse limit of an indexed family of quandles `Q : ι → Type v` along bonding quandle
homomorphisms `f hij : Q j →◃ Q i`, realized as a subquandle of the direct product `∀ i, Q i`
under coordinatewise operations. -/
@[expose]
def inverseLimitSubquandle {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) : Subquandle (∀ i, Q i) where
  carrier := {q : ∀ i, Q i | ∀ ⦃i j : ι⦄ (hij : i ≤ j), f hij (q j) = q i}
  act_mem' {q r} hq hr i j hij := by
    change f hij (q j ◃ r j) = q i ◃ r i
    rw [(f hij).map_act, hq hij, hr hij]
  invAct_mem' {q r} hq hr i j hij := by
    change f hij (q j ◃⁻¹ r j) = q i ◃⁻¹ r i
    rw [(f hij).map_invAct, hq hij, hr hij]

/-- Definitional unfolding of `Quandle.inverseLimitSubquandle`. -/
theorem inverseLimitSubquandle_def {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) :
    (inverseLimitSubquandle Q f : Set (∀ i, Q i)) =
      {q : ∀ i, Q i | ∀ ⦃i j : ι⦄ (hij : i ≤ j), f hij (q j) = q i} :=
  rfl

/-- Membership in `inverseLimitSubquandle Q f` is compatibility with all bonding homomorphisms. -/
@[simp, grind =]
theorem mem_inverseLimitSubquandle {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} {q : ∀ i, Q i} :
    q ∈ inverseLimitSubquandle Q f ↔ ∀ ⦃i j : ι⦄ (hij : i ≤ j), f hij (q j) = q i :=
  Iff.rfl

/-- Carrier type of the inverse limit of `(Q, f)`, inheriting its canonical coordinatewise
`Quandle` structure from `inverseLimitSubquandle Q f`. -/
abbrev InverseLimit {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) : Type (max u v) :=
  ↥(inverseLimitSubquandle Q f)

/-- Two elements of `InverseLimit Q f` are equal iff all of their coordinates agree. -/
theorem InverseLimit.ext {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} {q r : InverseLimit Q f}
    (h : ∀ i, q.val i = r.val i) : q = r :=
  Subtype.ext (funext h)

/-- Coordinatewise forward quandle action on `InverseLimit Q f`. -/
theorem InverseLimit.val_act {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (q r : InverseLimit Q f) (i : ι) :
    (q ◃ r).val i = q.val i ◃ r.val i :=
  rfl

/-- Coordinatewise inverse quandle action on `InverseLimit Q f`. -/
theorem InverseLimit.val_invAct {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (q r : InverseLimit Q f) (i : ι) :
    (q ◃⁻¹ r).val i = q.val i ◃⁻¹ r.val i :=
  rfl

/-- Compatibility of coordinates of `q : InverseLimit Q f` under `f hij`. -/
@[simp]
theorem InverseLimit.map_val {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} {i j : ι} (hij : i ≤ j) (q : InverseLimit Q f) :
    f hij (q.val j) = q.val i :=
  q.property hij

/-- Canonical `i`-th projection quandle homomorphism `InverseLimit Q f →◃ Q i`. -/
@[expose]
def inverseLimitProj {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) (i : ι) : InverseLimit Q f →◃ Q i :=
  (ShelfHom.piEval Q i).comp (inverseLimitSubquandle Q f).subtype

/-- Definitional unfolding of `Quandle.inverseLimitProj`. -/
theorem inverseLimitProj_def {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) (i : ι) :
    inverseLimitProj Q f i = (ShelfHom.piEval Q i).comp (inverseLimitSubquandle Q f).subtype := by
  rfl

/-- Evaluation of `inverseLimitProj Q f i` extracts the `i`-th coordinate. -/
@[simp, grind =]
theorem inverseLimitProj_apply {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) (i : ι) (q : InverseLimit Q f) :
    inverseLimitProj Q f i q = q.val i := by
  rfl

/-- Bonding maps commute with the limit projections as shelf homomorphisms. -/
theorem map_comp_inverseLimitProj {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) {i j : ι} (hij : i ≤ j) :
    (f hij).comp (inverseLimitProj Q f j) = inverseLimitProj Q f i := by
  ext q
  exact q.property hij

/-- Pointwise compatibility `f hij (inverseLimitProj Q f j q) = inverseLimitProj Q f i q` for
`q : InverseLimit Q f`. -/
theorem map_inverseLimitProj {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) {i j : ι} (hij : i ≤ j) (q : InverseLimit Q f) :
    f hij (inverseLimitProj Q f j q) = inverseLimitProj Q f i q :=
  q.property hij

/-- Universal cone lift into `InverseLimit Q f` for any shelf `T` and compatible family
`g i : T →◃ Q i`. -/
@[expose]
def inverseLimitLift {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) {T : Type w} [Shelf T] (g : ∀ i, T →◃ Q i)
    (hg : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (f hij).comp (g j) = g i) : T →◃ InverseLimit Q f where
  toFun t := ⟨fun i ↦ g i t, fun _ _ hij ↦ DFunLike.congr_fun (hg hij) t⟩
  map_act' := InverseLimit.ext fun i ↦ (g i).map_act

/-- Coordinate evaluation of `inverseLimitLift Q f g hg`. -/
@[simp, grind =]
theorem val_inverseLimitLift_apply {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) {T : Type w} [Shelf T] (g : ∀ i, T →◃ Q i)
    (hg : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (f hij).comp (g j) = g i) (t : T) (i : ι) :
    (inverseLimitLift Q f g hg t).val i = g i t := by
  rfl

/-- Composing `inverseLimitLift Q f g hg` with `inverseLimitProj Q f i` recovers `g i`. -/
@[simp]
theorem inverseLimitProj_comp_lift {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) {T : Type w} [Shelf T] (g : ∀ i, T →◃ Q i)
    (hg : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (f hij).comp (g j) = g i) (i : ι) :
    (inverseLimitProj Q f i).comp (inverseLimitLift Q f g hg) = g i := by
  ext t
  rfl

/-- Uniqueness of the universal cone lift into `InverseLimit Q f`. -/
theorem inverseLimitLift_unique {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) {T : Type w} [Shelf T] (g : ∀ i, T →◃ Q i)
    (hg : ∀ ⦃i j : ι⦄ (hij : i ≤ j), (f hij).comp (g j) = g i)
    (φ : T →◃ InverseLimit Q f) (hφ : ∀ i, (inverseLimitProj Q f i).comp φ = g i) :
    φ = inverseLimitLift Q f g hg := by
  refine DFunLike.ext φ (inverseLimitLift Q f g hg) fun t ↦ InverseLimit.ext fun i ↦ ?_
  simpa only [ShelfHom.comp_apply, inverseLimitProj_apply, val_inverseLimitLift_apply] using
    DFunLike.congr_fun (hφ i) t

/-- Universal property of `InverseLimit Q f` as a bijection between compatible cones from `T` and
shelf homomorphisms `T →◃ InverseLimit Q f`. -/
@[expose]
def inverseLimitLiftEquiv {ι : Type u} [Preorder ι] (Q : ι → Type v) [∀ i, Quandle (Q i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) (T : Type w) [Shelf T] :
    {g : ∀ i, T →◃ Q i // ∀ ⦃i j : ι⦄ (hij : i ≤ j), (f hij).comp (g j) = g i} ≃
      (T →◃ InverseLimit Q f) where
  toFun c := inverseLimitLift Q f c.val c.property
  invFun φ := ⟨fun i ↦ (inverseLimitProj Q f i).comp φ, fun _ _ hij ↦ by
    rw [← ShelfHom.comp_assoc, map_comp_inverseLimitProj Q f hij]⟩
  left_inv c := Subtype.ext (funext fun i ↦ inverseLimitProj_comp_lift Q f c.val c.property i)
  right_inv φ := (inverseLimitLift_unique Q f _ _ φ fun _ ↦ rfl).symm

/-- Forward evaluation of `inverseLimitLiftEquiv Q f T`. -/
@[simp]
theorem inverseLimitLiftEquiv_apply {ι : Type u} [Preorder ι] (Q : ι → Type v)
    [∀ i, Quandle (Q i)] (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) (T : Type w) [Shelf T]
    (c : {g : ∀ i, T →◃ Q i // ∀ ⦃i j : ι⦄ (hij : i ≤ j), (f hij).comp (g j) = g i}) :
    inverseLimitLiftEquiv Q f T c = inverseLimitLift Q f c.val c.property := by
  rfl

/-- Inverse evaluation of `inverseLimitLiftEquiv Q f T` at coordinate `i`. -/
@[simp]
theorem inverseLimitLiftEquiv_symm_apply {ι : Type u} [Preorder ι] (Q : ι → Type v)
    [∀ i, Quandle (Q i)] (f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)) (T : Type w) [Shelf T]
    (φ : T →◃ InverseLimit Q f) (i : ι) :
    ((inverseLimitLiftEquiv Q f T).symm φ).val i = (inverseLimitProj Q f i).comp φ := by
  rfl

/-- An inverse limit of involutory quandles (keis) is involutory. -/
theorem isInvolutory_inverseLimit {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (h : ∀ i, Rack.IsInvolutory (Q i)) :
    Rack.IsInvolutory (InverseLimit Q f) := by
  rw [Rack.isInvolutory_iff]
  intro q r
  exact InverseLimit.ext fun i ↦ h i (q.val i) (r.val i)

/-- An inverse limit of trivial quandles is trivial. -/
theorem isTrivial_inverseLimit {ι : Type u} [Preorder ι] {Q : ι → Type v} [∀ i, Quandle (Q i)]
    {f : ∀ ⦃i j : ι⦄, i ≤ j → (Q j →◃ Q i)} (h : ∀ i, Shelf.IsTrivial (Q i)) :
    Shelf.IsTrivial (InverseLimit Q f) := by
  intro q r
  exact InverseLimit.ext fun i ↦ h i (q.val i) (r.val i)

/-- Constant indexed family `fun _ : ι ↦ Q` with identity bonding maps forms an inverse system of
quandles. -/
theorem isInverseSystem_const {ι : Type u} [Preorder ι] (Q : Type v) [Quandle Q] :
    IsInverseSystem (fun _ : ι ↦ Q) (fun ⦃_ _ : ι⦄ _ ↦ ShelfHom.id Q) :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

/-- Canonical quandle isomorphism `Q ≃◃ InverseLimit (fun _ : PUnit.{u + 1} ↦ Q)
(fun _ _ _ ↦ ShelfHom.id Q)` over a one-point directed index set. -/
def constPUnitInverseLimitEquiv (Q : Type v) [Quandle Q] :
    Q ≃◃ InverseLimit (fun _ : PUnit.{u + 1} ↦ Q)
      (fun ⦃_ _ : PUnit.{u + 1}⦄ _ ↦ ShelfHom.id Q) where
  toFun x := ⟨fun _ ↦ x, fun _ _ _ ↦ rfl⟩
  invFun q := q.val PUnit.unit
  left_inv _ := rfl
  right_inv _ := InverseLimit.ext fun ⟨⟩ ↦ rfl
  map_act' := rfl

end InverseSystems

section Profinite

/-- A quandle `Q : Type u` is profinite if it is isomorphic to the inverse limit of an inverse
system of finite quandles over a directed preordered index set. -/
def IsProfinite (Q : Type u) [Quandle Q] : Prop :=
  ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (S : ι → Type u)
    (_ : ∀ i, Quandle (S i)) (_ : ∀ i, Finite (S i))
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (S j →◃ S i)),
    IsInverseSystem S f ∧ Nonempty (Q ≃◃ InverseLimit S f)

/-- Definitional unfolding of `Quandle.IsProfinite`. -/
theorem isProfinite_def (Q : Type u) [Quandle Q] :
    IsProfinite Q =
      ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (S : ι → Type u)
        (_ : ∀ i, Quandle (S i)) (_ : ∀ i, Finite (S i))
        (f : ∀ ⦃i j : ι⦄, i ≤ j → (S j →◃ S i)),
        IsInverseSystem S f ∧ Nonempty (Q ≃◃ InverseLimit S f) := by
  rfl

/-- Characterization of `Quandle.IsProfinite Q` via directed inverse systems of finite quandles. -/
theorem isProfinite_iff {Q : Type u} [Quandle Q] :
    IsProfinite Q ↔
      ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (S : ι → Type u)
        (_ : ∀ i, Quandle (S i)) (_ : ∀ i, Finite (S i))
        (f : ∀ ⦃i j : ι⦄, i ≤ j → (S j →◃ S i)),
        IsInverseSystem S f ∧ Nonempty (Q ≃◃ InverseLimit S f) := by
  rfl

/-- Profiniteness transports along quandle isomorphisms `Q₁ ≃◃ Q₂`. -/
theorem IsProfinite.of_equiv {Q₁ Q₂ : Type u} [Quandle Q₁] [Quandle Q₂]
    (h : IsProfinite Q₁) (e : Q₁ ≃◃ Q₂) : IsProfinite Q₂ := by
  obtain ⟨ι, hpre, hdir, S, hQ, hfin, f, hsys, ⟨eS⟩⟩ := h
  exact ⟨ι, hpre, hdir, S, hQ, hfin, f, hsys, ⟨e.symm.trans eS⟩⟩

/-- Profiniteness is invariant under quandle equivalence. -/
theorem isProfinite_congr {Q₁ Q₂ : Type u} [Quandle Q₁] [Quandle Q₂] (e : Q₁ ≃◃ Q₂) :
    IsProfinite Q₁ ↔ IsProfinite Q₂ :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- Every finite quandle is profinite, realized as the inverse limit over `PUnit`. -/
theorem isProfinite_of_finite (Q : Type u) [Quandle Q] [Finite Q] : IsProfinite Q :=
  ⟨PUnit.{u + 1}, inferInstance, inferInstance, fun _ ↦ Q, inferInstance, fun _ ↦ ‹Finite Q›,
    fun ⦃_ _⦄ _ ↦ ShelfHom.id Q, isInverseSystem_const Q, ⟨constPUnitInverseLimitEquiv Q⟩⟩

/-- The inverse limit of any directed inverse system of finite quandles in `Type u` is profinite. -/
theorem isProfinite_inverseLimit {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)]
    (S : ι → Type u) [∀ i, Quandle (S i)] [hfin : ∀ i, Finite (S i)]
    (f : ∀ ⦃i j : ι⦄, i ≤ j → (S j →◃ S i)) (hsys : IsInverseSystem S f) :
    IsProfinite (InverseLimit S f) :=
  ⟨ι, ‹Preorder ι›, ‹IsDirected ι (· ≤ ·)›, S, ‹∀ i, Quandle (S i)›, hfin, f, hsys,
    ⟨ShelfEquiv.refl (InverseLimit S f)⟩⟩

/-- Equivalence adding `Nonempty ι` to the directed index set in `Quandle.IsProfinite`: if `ι` is
empty then `InverseLimit S f` is a singleton, hence finite and realized over `PUnit`. -/
theorem isProfinite_iff_nonempty_index {Q : Type u} [Quandle Q] :
    IsProfinite Q ↔
      ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
        (S : ι → Type u) (_ : ∀ i, Quandle (S i)) (_ : ∀ i, Finite (S i))
        (f : ∀ ⦃i j : ι⦄, i ≤ j → (S j →◃ S i)),
        IsInverseSystem S f ∧ Nonempty (Q ≃◃ InverseLimit S f) := by
  refine ⟨fun ⟨ι, hpre, hdir, S, hQ, hfin, f, hsys, ⟨e⟩⟩ ↦ ?_,
    fun ⟨ι, hpre, hdir, _, S, hQ, hfin, f, hsys, he⟩ ↦
      ⟨ι, hpre, hdir, S, hQ, hfin, f, hsys, he⟩⟩
  by_cases hne : Nonempty ι
  · exact ⟨ι, hpre, hdir, hne, S, hQ, hfin, f, hsys, ⟨e⟩⟩
  · have hemp : IsEmpty ι := not_nonempty_iff.mp hne
    have hsub : Subsingleton (InverseLimit S f) :=
      ⟨fun q r ↦ InverseLimit.ext fun i ↦ hemp.elim i⟩
    have hsubQ : Subsingleton Q := e.injective.subsingleton
    have hfinQ : Finite Q := Finite.of_subsingleton
    exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance,
      fun _ ↦ Q, inferInstance, fun _ ↦ hfinQ, fun ⦃_ _⦄ _ ↦ ShelfHom.id Q,
      isInverseSystem_const Q, ⟨constPUnitInverseLimitEquiv Q⟩⟩

end Profinite

/-- Open conjecture on profinite quandles: the subquandle lattice of every profinite quandle is
complemented. -/
def ProfiniteComplementedConjecture : Prop :=
  ∀ (Q : Type u) [Quandle Q], IsProfinite Q → ComplementedLattice (Subquandle Q)

/-- Definitional unfolding of `Quandle.ProfiniteComplementedConjecture`. -/
theorem profiniteComplementedConjecture_def :
    ProfiniteComplementedConjecture.{u} =
      ∀ (Q : Type u) [Quandle Q], IsProfinite Q → ComplementedLattice (Subquandle Q) := by
  rfl

/-- Equivalence characterization of `Quandle.ProfiniteComplementedConjecture`. -/
theorem profiniteComplementedConjecture_iff :
    ProfiniteComplementedConjecture.{u} ↔
      ∀ (Q : Type u) [Quandle Q], IsProfinite Q → ComplementedLattice (Subquandle Q) := by
  rfl

end Quandle
