module

public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Algebra.Quaternion.ComplexSubfield
public import TauCeti.Analysis.Matrix.UnitaryGroup.MaximalTorus
public import TauCeti.Analysis.Matrix.UnitaryGroup.Weyl
public import TauCeti.LinearAlgebra.Matrix.BlockSucc

import TauCeti.Analysis.Quaternion.UnitaryMatrix

/-!
# Classical Compact Matrix Groups, Maximal Tori, Weyl Actions, and Simultaneous Conjugacy

This module develops the (under standard Lean axioms) algebraic theory of the classical compact
matrix families
$\mathrm{U}(n)$, $\mathrm{SU}(n)$, and $\mathrm{Sp}(n) = \mathrm{U}(M_n(\mathbb{H}))$ on their
canonical Mathlib carriers `Matrix.unitaryGroup (Fin n) ℂ`,
`Matrix.specialUnitaryGroup (Fin n) ℂ`, and `unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])`:

1. **Inductive block inclusions, determinant map, and rank-one isomorphisms**: injective
   upper-left block embeddings `unitarySuccEmb`, `specialUnitarySuccEmb`, and
   `compactSymplecticSuccEmb` via `Matrix.blockSucc`; the determinant homomorphism
   `unitaryDetHom : Matrix.unitaryGroup (Fin n) ℂ →* Circle` (and its `U(1)`-valued companion
   `unitaryDetToUnitaryOne`), its compatibility with block inclusion, exact kernel identification
   with `SU(n)`, and surjectivity for $n \ge 1$; and the base-case equivalences
   `specialUnitaryOneUnique` ($\mathrm{SU}(1) \cong 1$), `unitaryOneMulEquivCircle`
   ($\mathrm{U}(1) \simeq^* S^1$), and `compactSymplecticOneMulEquivSU2`
   ($\mathrm{Sp}(1) \simeq^* \mathrm{SU}(2)$).
2. **Maximal tori and Weyl actions**: the canonical diagonal tori `unitaryMaximalTorus`,
   `specialUnitaryMaximalTorus`, and `compactSymplecticMaximalTorus`, with explicit `MulEquiv`
   parametrizations by `Fin n → Circle` (for $\mathrm{U}(n)$ and $\mathrm{Sp}(n)$) and
   determinant-one diagonal tuples (for $\mathrm{SU}(n)$), together with explicit permutation
   conjugation actions of `Equiv.Perm (Fin n)` in $\mathrm{U}(n)$, $\mathrm{SU}(n)$, and
   $\mathrm{Sp}(n)$ and coordinatewise sign-inversion conjugation via $j \in \mathbb{H}$ in
   $\mathrm{Sp}(n)$.
3. **Simultaneous conjugacy into a torus (Borel torus-applicability)**: the group-theoretic
   predicate `Group.IsSimultaneouslyConjugateToTorus T`, asserting that every commutative
   subgroup $H \le G$ is conjugate into $T$; transport along group isomorphisms and closure under
   binary direct products; simultaneous conjugacy into the maximal torus for $\mathrm{U}(n)$,
   $\mathrm{SU}(n)$, $\mathrm{Sp}(1)$, and $\mathrm{Sp}(n)$ for all $n \in \mathbb{N}$ (proved
   under standard Lean axioms via right-$\mathbb{H}$-linear spectral induction); and a sharp
   negative witness
   refuting simultaneous conjugacy for $\mathrm{SO}(3)$ relative to the block $\mathrm{SO}(2)$
   torus via the Klein four-subgroup.

## Main declarations

- `Matrix.unitarySuccEmb`, `Matrix.unitarySuccEmb_injective`,
  `Matrix.specialUnitarySuccEmb`, `Matrix.specialUnitarySuccEmb_injective`,
  `Matrix.compactSymplecticSuccEmb`, `Matrix.compactSymplecticSuccEmb_injective`:
  inductive block-diagonal inclusions for $\mathrm{U}(n)$, $\mathrm{SU}(n)$, and $\mathrm{Sp}(n)$.
- `Matrix.unitaryDetHom`, `Matrix.unitaryDetToUnitaryOne`,
  `Matrix.unitaryDetHom_comp_unitarySuccEmb`, `Matrix.ker_unitaryDetHom`,
  `Matrix.unitaryDetHom_surjective`:
  determinant homomorphism on $\mathrm{U}(n)$ with exact kernel $\mathrm{SU}(n)$.
- `Matrix.specialUnitaryOneUnique`, `Matrix.unitaryOneMulEquivCircle`,
  `Matrix.compactSymplecticOneMulEquivSU2`:
  rank-one structural isomorphisms.
- `Matrix.unitaryMaximalTorus`, `Matrix.unitaryMaximalTorusMulEquiv`,
  `Matrix.specialUnitaryMaximalTorus`, `Matrix.mem_specialUnitaryMaximalTorus_iff`,
  `Matrix.compactSymplecticMaximalTorus`, `Matrix.compactSymplecticMaximalTorusMulEquiv`:
  maximal tori and explicit circle-tuple parametrizations.
- `Matrix.unitaryPermConj_torus`, `Matrix.specialUnitaryPermConj_torus`,
  `Matrix.compactSymplecticPermConj_torus`, `Matrix.compactSymplecticSignConj_torus`:
  explicit Weyl group actions on the maximal tori of $\mathrm{U}(n)$, $\mathrm{SU}(n)$, and
  $\mathrm{Sp}(n)$.
- `Group.IsSimultaneouslyConjugateToTorus`, `Group.isSimultaneouslyConjugateToTorus_iff`,
  `Group.isSimultaneouslyConjugateToTorus_prod`,
  `Matrix.isSimultaneouslyConjugateToTorus_unitaryGroup`,
  `Matrix.isSimultaneouslyConjugateToTorus_specialUnitaryGroup`,
  `Matrix.isSimultaneouslyConjugateToTorus_compactSymplecticOne`,
  `Matrix.isSimultaneouslyConjugateToTorus_compactSymplectic`,
  `Matrix.not_isSimultaneouslyConjugateToTorus_specialOrthogonalThree`:
  Borel simultaneous-conjugacy theory for classical compact matrix families and a sharp
  counterexample in $\mathrm{SO}(3)$.

## Source correspondence

- `sec:gt-compact-lie` — Module overview of classical compact matrix families, maximal tori, Weyl
  actions, and simultaneous conjugacy.
- `def:gt-compact-lie-block-det` — `Matrix.unitarySuccEmb`, `Matrix.specialUnitarySuccEmb`,
  `Matrix.compactSymplecticSuccEmb`, `Matrix.unitaryDetHom`, `Matrix.unitaryDetToUnitaryOne`,
  `Matrix.specialUnitaryInclUnitary`.
- `prop:gt-compact-lie-block-det` — `Matrix.unitarySuccEmb_injective`,
  `Matrix.specialUnitarySuccEmb_injective`, `Matrix.compactSymplecticSuccEmb_injective`,
  `Matrix.unitaryDetHom_comp_unitarySuccEmb`, `Matrix.ker_unitaryDetHom`,
  `Matrix.unitaryDetHom_surjective`.
- `prop:gt-compact-lie-base-cases` — `Matrix.specialUnitaryOneUnique`,
  `Matrix.unitaryOneMulEquivCircle`, `Matrix.compactSymplecticOneMulEquivSU2`.
- `def:gt-compact-lie-tori` — `Matrix.unitaryMaximalTorus`, `Matrix.unitaryMaximalTorusMulEquiv`,
  `Matrix.specialUnitaryMaximalTorus`, `Matrix.compactSymplecticTorusHom`,
  `Matrix.compactSymplecticMaximalTorus`, `Matrix.compactSymplecticMaximalTorusMulEquiv`.
- `prop:gt-compact-lie-weyl` — `Matrix.unitaryPermConj_torus`,
  `Matrix.specialUnitaryPermMatrix`, `Matrix.specialUnitaryPermConj_torus`,
  `Matrix.compactSymplecticPermUnitary`, `Matrix.compactSymplecticPermConj_torus`,
  `Matrix.compactSymplecticSignFlip`, `Matrix.compactSymplecticSignConj_torus`.
- `def:gt-compact-lie-simul-conj` — `Group.IsSimultaneouslyConjugateToTorus`,
  `Group.isSimultaneouslyConjugateToTorus_iff`,
  `Group.IsSimultaneouslyConjugateToTorus.congr`,
  `Group.isSimultaneouslyConjugateToTorus_prod`.
- `thm:gt-compact-lie-simul-conj-unitary` —
  `Matrix.isSimultaneouslyConjugateToTorus_unitaryGroup`,
  `Matrix.isSimultaneouslyConjugateToTorus_specialUnitaryGroup`.
- `thm:gt-compact-lie-simul-conj-symplectic` —
  `Matrix.isSimultaneouslyConjugateToTorus_compactSymplecticOne`,
  `Matrix.isSimultaneouslyConjugateToTorus_compactSymplectic`.
- `prop:gt-compact-lie-so3-counterexample` —
  `Matrix.not_isSimultaneouslyConjugateToTorus_specialOrthogonalThree`.
-/

@[expose] public section

open scoped Matrix Quaternion

namespace Group

section SimultaneousConjugacy

/-- A subgroup $T \le G$ has the **simultaneous conjugacy property** (Borel torus-applicability)
when every commutative subgroup $H \le G$ can be conjugated into $T$ by a single element of $G$. -/
def IsSimultaneouslyConjugateToTorus {G : Type*} [Group G] (T : Subgroup G) : Prop :=
  ∀ H : Subgroup G, (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) → ∃ g : G, ∀ h ∈ H, g * h * g⁻¹ ∈ T

/-- Unfolding characterization of `Group.IsSimultaneouslyConjugateToTorus`. -/
@[simp, grind =]
theorem isSimultaneouslyConjugateToTorus_iff {G : Type*} [Group G] (T : Subgroup G) :
    IsSimultaneouslyConjugateToTorus T ↔
      ∀ H : Subgroup G, (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) →
        ∃ g : G, ∀ h ∈ H, g * h * g⁻¹ ∈ T :=
  Iff.rfl

/-- Simultaneous conjugacy into a torus transfers across group isomorphisms. -/
theorem IsSimultaneouslyConjugateToTorus.congr {G K : Type*} [Group G] [Group K]
    {T : Subgroup G} {S : Subgroup K} (e : G ≃* K) (he : T.map e.toMonoidHom = S)
    (hT : IsSimultaneouslyConjugateToTorus T) : IsSimultaneouslyConjugateToTorus S := by
  intro H hcomm
  let H' : Subgroup G := H.comap e.toMonoidHom
  have hcomm' : ∀ a ∈ H', ∀ b ∈ H', a * b = b * a := fun a ha b hb ↦
    e.injective (by simpa only [map_mul] using hcomm (e a) ha (e b) hb)
  obtain ⟨g, hg⟩ := hT H' hcomm'
  refine ⟨e g, fun h hh ↦ ?_⟩
  have hmem : e.symm h ∈ H' := by
    change e (e.symm h) ∈ H
    simpa using hh
  rw [← he]
  exact ⟨g * e.symm h * g⁻¹, hg (e.symm h) hmem, by simp⟩

/-- In any commutative group $G$, the full subgroup $\top$ trivially satisfies simultaneous
conjugacy. -/
theorem isSimultaneouslyConjugateToTorus_top_of_comm {G : Type*} [CommGroup G] :
    IsSimultaneouslyConjugateToTorus (⊤ : Subgroup G) :=
  fun _ _ ↦ ⟨1, fun _ _ ↦ trivial⟩

/-- Simultaneous conjugacy into a torus is closed under binary direct products: if $(G, T_G)$ and
$(K, T_K)$ satisfy simultaneous conjugacy, then so does $(G \times K, T_G \times T_K)$. -/
theorem isSimultaneouslyConjugateToTorus_prod {G K : Type*} [Group G] [Group K]
    {TG : Subgroup G} {TK : Subgroup K}
    (hG : IsSimultaneouslyConjugateToTorus TG) (hK : IsSimultaneouslyConjugateToTorus TK) :
    IsSimultaneouslyConjugateToTorus (TG.prod TK) := by
  intro H hcomm
  have hcommG :
      ∀ a ∈ H.map (MonoidHom.fst G K), ∀ b ∈ H.map (MonoidHom.fst G K), a * b = b * a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg Prod.fst (hcomm x hx y hy)
  have hcommK :
      ∀ a ∈ H.map (MonoidHom.snd G K), ∀ b ∈ H.map (MonoidHom.snd G K), a * b = b * a := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg Prod.snd (hcomm x hx y hy)
  obtain ⟨g, hg⟩ := hG _ hcommG
  obtain ⟨k, hk⟩ := hK _ hcommK
  exact ⟨(g, k), fun h hh ↦ ⟨hg h.1 ⟨h, hh, rfl⟩, hk h.2 ⟨h, hh, rfl⟩⟩⟩

end SimultaneousConjugacy

end Group

namespace Matrix

/-! ### Block inclusions for `U(n)`, `SU(n)`, and `Sp(n)` -/

section BlockInclusions

/-- A matrix `M` over a star semiring `R` is unitary if and only if its upper-left block extension
`Matrix.blockSucc M` is unitary. -/
@[simp]
theorem blockSucc_mem_unitary_iff {R : Type*} [Semiring R] [StarRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    blockSucc M ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) R) ↔
      M ∈ unitary (Matrix (Fin n) (Fin n) R) := by
  rw [Unitary.mem_iff, Unitary.mem_iff, star_eq_conjTranspose, star_eq_conjTranspose,
    conjTranspose_blockSucc, ← blockSucc_mul, ← blockSucc_mul, ← blockSucc_one]
  exact and_congr blockSucc_injective.eq_iff blockSucc_injective.eq_iff

/-- A matrix `M` over a commutative star ring `R` is special unitary if and only if its upper-left
block extension `Matrix.blockSucc M` is special unitary. -/
@[simp]
theorem blockSucc_mem_specialUnitaryGroup_iff {R : Type*} [CommRing R] [StarRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} :
    blockSucc M ∈ specialUnitaryGroup (Fin (n + 1)) R ↔
      M ∈ specialUnitaryGroup (Fin n) R := by
  rw [mem_specialUnitaryGroup_iff, mem_specialUnitaryGroup_iff,
    blockSucc_mem_unitary_iff, det_blockSucc]

/-- The inductive block inclusion $\mathrm{U}(n) \hookrightarrow \mathrm{U}(n+1)$ placing a unitary
matrix in the upper-left $n \times n$ block and $1$ in the $(n, n)$-entry. -/
def unitarySuccEmb (n : ℕ) : unitaryGroup (Fin n) ℂ →* unitaryGroup (Fin (n + 1)) ℂ where
  toFun U := ⟨blockSucc (U : Matrix (Fin n) (Fin n) ℂ), blockSucc_mem_unitary_iff.mpr U.property⟩
  map_one' := Subtype.ext blockSucc_one
  map_mul' U V := Subtype.ext (blockSucc_mul U.val V.val)

/-- The underlying matrix of `Matrix.unitarySuccEmb n U` is `Matrix.blockSucc U`. -/
theorem unitarySuccEmb_def (n : ℕ) (U : unitaryGroup (Fin n) ℂ) :
    (unitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      blockSucc (U : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

/-- Upper-left block entry of `Matrix.unitarySuccEmb`. -/
@[simp, grind =]
theorem unitarySuccEmb_apply_castSucc_castSucc {n : ℕ} (U : unitaryGroup (Fin n) ℂ)
    (i j : Fin n) :
    (unitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc j.castSucc =
      (U : Matrix (Fin n) (Fin n) ℂ) i j :=
  blockSucc_castSucc_castSucc U.val i j

/-- Last column off-diagonal entry of `Matrix.unitarySuccEmb`. -/
@[simp, grind =]
theorem unitarySuccEmb_apply_castSucc_last {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (i : Fin n) :
    (unitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc (Fin.last n) = 0 :=
  blockSucc_castSucc_last U.val i

/-- Last row off-diagonal entry of `Matrix.unitarySuccEmb`. -/
@[simp, grind =]
theorem unitarySuccEmb_apply_last_castSucc {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (j : Fin n) :
    (unitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) j.castSucc = 0 :=
  blockSucc_last_castSucc U.val j

/-- Bottom-right corner entry of `Matrix.unitarySuccEmb`. -/
@[simp, grind =]
theorem unitarySuccEmb_apply_last_last {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    (unitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) (Fin.last n) = 1 :=
  blockSucc_last_last U.val

/-- The inductive block inclusion $\mathrm{U}(n) \hookrightarrow \mathrm{U}(n+1)$ is injective. -/
theorem unitarySuccEmb_injective (n : ℕ) : Function.Injective (unitarySuccEmb n) :=
  fun _ _ h ↦ Subtype.ext (blockSucc_injective (congrArg Subtype.val h))

/-- The inductive block inclusion $\mathrm{SU}(n) \hookrightarrow \mathrm{SU}(n+1)$ placing a
special unitary matrix in the upper-left $n \times n$ block and $1$ in the $(n, n)$-entry. -/
def specialUnitarySuccEmb (n : ℕ) :
    specialUnitaryGroup (Fin n) ℂ →* specialUnitaryGroup (Fin (n + 1)) ℂ where
  toFun U :=
    ⟨blockSucc (U : Matrix (Fin n) (Fin n) ℂ), blockSucc_mem_specialUnitaryGroup_iff.mpr U.property⟩
  map_one' := Subtype.ext blockSucc_one
  map_mul' U V := Subtype.ext (blockSucc_mul U.val V.val)

/-- The underlying matrix of `Matrix.specialUnitarySuccEmb n U` is `Matrix.blockSucc U`. -/
theorem specialUnitarySuccEmb_def (n : ℕ) (U : specialUnitaryGroup (Fin n) ℂ) :
    (specialUnitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      blockSucc (U : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

/-- Upper-left block entry of `Matrix.specialUnitarySuccEmb`. -/
@[simp, grind =]
theorem specialUnitarySuccEmb_apply_castSucc_castSucc {n : ℕ}
    (U : specialUnitaryGroup (Fin n) ℂ) (i j : Fin n) :
    (specialUnitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc j.castSucc =
      (U : Matrix (Fin n) (Fin n) ℂ) i j :=
  blockSucc_castSucc_castSucc U.val i j

/-- Last column off-diagonal entry of `Matrix.specialUnitarySuccEmb`. -/
@[simp, grind =]
theorem specialUnitarySuccEmb_apply_castSucc_last {n : ℕ}
    (U : specialUnitaryGroup (Fin n) ℂ) (i : Fin n) :
    (specialUnitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i.castSucc (Fin.last n) =
      0 :=
  blockSucc_castSucc_last U.val i

/-- Last row off-diagonal entry of `Matrix.specialUnitarySuccEmb`. -/
@[simp, grind =]
theorem specialUnitarySuccEmb_apply_last_castSucc {n : ℕ}
    (U : specialUnitaryGroup (Fin n) ℂ) (j : Fin n) :
    (specialUnitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (Fin.last n) j.castSucc =
      0 :=
  blockSucc_last_castSucc U.val j

/-- Bottom-right corner entry of `Matrix.specialUnitarySuccEmb`. -/
@[simp, grind =]
theorem specialUnitarySuccEmb_apply_last_last {n : ℕ} (U : specialUnitaryGroup (Fin n) ℂ) :
    (specialUnitarySuccEmb n U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
      (Fin.last n) (Fin.last n) = 1 :=
  blockSucc_last_last U.val

/-- The inductive block inclusion $\mathrm{SU}(n) \hookrightarrow \mathrm{SU}(n+1)$ is
injective. -/
theorem specialUnitarySuccEmb_injective (n : ℕ) :
    Function.Injective (specialUnitarySuccEmb n) :=
  fun _ _ h ↦ Subtype.ext (blockSucc_injective (congrArg Subtype.val h))

/-- The inductive block inclusion $\mathrm{Sp}(n) \hookrightarrow \mathrm{Sp}(n+1)$ on
quaternionic unitary matrices `unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])`, placing a matrix in the
upper-left $n \times n$ block and $1$ in the $(n, n)$-entry. -/
def compactSymplecticSuccEmb (n : ℕ) :
    unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) →* unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) where
  toFun U := ⟨blockSucc U.val, blockSucc_mem_unitary_iff.mpr U.property⟩
  map_one' := Subtype.ext blockSucc_one
  map_mul' U V := Subtype.ext (blockSucc_mul U.val V.val)

/-- The underlying matrix of `Matrix.compactSymplecticSuccEmb n U` is `Matrix.blockSucc U.1`. -/
theorem compactSymplecticSuccEmb_def (n : ℕ) (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    (compactSymplecticSuccEmb n U).val = blockSucc U.val :=
  rfl

/-- Upper-left block entry of `Matrix.compactSymplecticSuccEmb`. -/
@[simp, grind =]
theorem compactSymplecticSuccEmb_apply_castSucc_castSucc {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (i j : Fin n) :
    (compactSymplecticSuccEmb n U).val i.castSucc j.castSucc = U.val i j :=
  blockSucc_castSucc_castSucc U.val i j

/-- Last column off-diagonal entry of `Matrix.compactSymplecticSuccEmb`. -/
@[simp, grind =]
theorem compactSymplecticSuccEmb_apply_castSucc_last {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (i : Fin n) :
    (compactSymplecticSuccEmb n U).val i.castSucc (Fin.last n) = 0 :=
  blockSucc_castSucc_last U.val i

/-- Last row off-diagonal entry of `Matrix.compactSymplecticSuccEmb`. -/
@[simp, grind =]
theorem compactSymplecticSuccEmb_apply_last_castSucc {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (j : Fin n) :
    (compactSymplecticSuccEmb n U).val (Fin.last n) j.castSucc = 0 :=
  blockSucc_last_castSucc U.val j

/-- Bottom-right corner entry of `Matrix.compactSymplecticSuccEmb`. -/
@[simp, grind =]
theorem compactSymplecticSuccEmb_apply_last_last {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    (compactSymplecticSuccEmb n U).val (Fin.last n) (Fin.last n) = 1 :=
  blockSucc_last_last U.val

/-- The inductive block inclusion $\mathrm{Sp}(n) \hookrightarrow \mathrm{Sp}(n+1)$ is
injective. -/
theorem compactSymplecticSuccEmb_injective (n : ℕ) :
    Function.Injective (compactSymplecticSuccEmb n) :=
  fun _ _ h ↦ Subtype.ext (blockSucc_injective (congrArg Subtype.val h))

end BlockInclusions

/-! ### Determinant homomorphism and base-case group isomorphisms -/

section DeterminantAndBaseCases

/-- The canonical subgroup inclusion $\mathrm{SU}(n) \hookrightarrow \mathrm{U}(n)$. -/
def specialUnitaryInclUnitary (n : ℕ) :
    specialUnitaryGroup (Fin n) ℂ →* unitaryGroup (Fin n) ℂ where
  toFun U := ⟨U.val, specialUnitaryGroup_le_unitaryGroup U.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Underlying matrix of `Matrix.specialUnitaryInclUnitary`. -/
@[simp, grind =]
theorem coe_specialUnitaryInclUnitary {n : ℕ} (U : specialUnitaryGroup (Fin n) ℂ) :
    (specialUnitaryInclUnitary n U : Matrix (Fin n) (Fin n) ℂ) = U.val :=
  rfl

/-- The inclusion $\mathrm{SU}(n) \hookrightarrow \mathrm{U}(n)$ is injective. -/
theorem specialUnitaryInclUnitary_injective (n : ℕ) :
    Function.Injective (specialUnitaryInclUnitary n) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun X : unitaryGroup (Fin n) ℂ ↦ X.val) h)

/-- The determinant homomorphism $\det : \mathrm{U}(n) \to^* S^1$. -/
noncomputable def unitaryDetHom (n : ℕ) : unitaryGroup (Fin n) ℂ →* Circle :=
  UnitaryGroup.detCircle

/-- Evaluation of `Matrix.unitaryDetHom` as a complex scalar equals the matrix determinant. -/
@[simp, grind =]
theorem coe_unitaryDetHom {n : ℕ} (U : unitaryGroup (Fin n) ℂ) :
    (unitaryDetHom n U : ℂ) = (U : Matrix (Fin n) (Fin n) ℂ).det :=
  UnitaryGroup.coe_detCircle U

/-- The rank-one isomorphism $\mathrm{U}(1) \simeq^* S^1$ sending a $1 \times 1$ unitary matrix
to its $(0, 0)$ entry. -/
noncomputable def unitaryOneMulEquivCircle : unitaryGroup (Fin 1) ℂ ≃* Circle where
  toFun U := ⟨(U : Matrix (Fin 1) (Fin 1) ℂ) 0 0,
    mem_sphere_zero_iff_norm.mpr <| by
      have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0)
        (mem_unitaryGroup_iff'.mp U.property)
      simp only [Matrix.mul_apply, Fin.sum_univ_one, star_apply, Complex.star_def,
        Matrix.one_apply_eq] at h
      have hsq : Complex.normSq ((U : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = 1 := by
        rw [← Complex.ofReal_inj, Complex.normSq_eq_conj_mul_self, h, Complex.ofReal_one]
      rw [Complex.norm_def, hsq, Real.sqrt_one]⟩
  invFun z := ⟨diagonal fun _ ↦ (z : ℂ),
    diagonal_mem_unitary.mpr (Pi.const_mem_unitary_iff.mpr z.coe_mem_unitary)⟩
  left_inv U := by ext i j; fin_cases i; fin_cases j; simp
  right_inv z := by ext; simp
  map_mul' U V := Circle.ext <| by
    change ((U : Matrix (Fin 1) (Fin 1) ℂ) * (V : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 =
      (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (V : Matrix (Fin 1) (Fin 1) ℂ) 0 0
    simp [Matrix.mul_apply]

/-- Forward evaluation of `Matrix.unitaryOneMulEquivCircle`. -/
@[simp, grind =]
theorem coe_unitaryOneMulEquivCircle_apply (U : unitaryGroup (Fin 1) ℂ) :
    (unitaryOneMulEquivCircle U : ℂ) = (U : Matrix (Fin 1) (Fin 1) ℂ) 0 0 :=
  rfl

/-- Inverse evaluation of `Matrix.unitaryOneMulEquivCircle`. -/
@[simp, grind =]
theorem unitaryOneMulEquivCircle_symm_apply (z : Circle) (i j : Fin 1) :
    (unitaryOneMulEquivCircle.symm z : Matrix (Fin 1) (Fin 1) ℂ) i j = (z : ℂ) := by
  fin_cases i; fin_cases j
  change (diagonal fun _ : Fin 1 ↦ (z : ℂ)) 0 0 = (z : ℂ)
  simp

/-- The determinant homomorphism $\mathrm{U}(n) \to^* \mathrm{U}(1)$ obtained by composing
`Matrix.unitaryDetHom` with `Matrix.unitaryOneMulEquivCircle.symm`. -/
noncomputable def unitaryDetToUnitaryOne (n : ℕ) :
    unitaryGroup (Fin n) ℂ →* unitaryGroup (Fin 1) ℂ :=
  unitaryOneMulEquivCircle.symm.toMonoidHom.comp (unitaryDetHom n)

/-- Entrywise evaluation of `Matrix.unitaryDetToUnitaryOne`. -/
@[simp, grind =]
theorem unitaryDetToUnitaryOne_apply {n : ℕ} (U : unitaryGroup (Fin n) ℂ) (i j : Fin 1) :
    (unitaryDetToUnitaryOne n U : Matrix (Fin 1) (Fin 1) ℂ) i j =
      (U : Matrix (Fin n) (Fin n) ℂ).det := by
  simp [unitaryDetToUnitaryOne]

/-- The determinant homomorphism commutes with the inductive block inclusion
$\mathrm{U}(n) \hookrightarrow \mathrm{U}(n+1)$. -/
@[simp]
theorem unitaryDetHom_comp_unitarySuccEmb (n : ℕ) :
    (unitaryDetHom (n + 1)).comp (unitarySuccEmb n) = unitaryDetHom n := by
  ext U
  simp [unitarySuccEmb_def]

/-- The kernel of `Matrix.unitaryDetHom n` is precisely the image of
$\mathrm{SU}(n) \hookrightarrow \mathrm{U}(n)$. -/
theorem ker_unitaryDetHom (n : ℕ) :
    (unitaryDetHom n).ker = (specialUnitaryInclUnitary n).range := by
  ext U
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range, Circle.ext_iff, coe_unitaryDetHom,
    Circle.coe_one]
  exact ⟨fun hdet ↦ ⟨⟨U.val, U.property, hdet⟩, Subtype.ext rfl⟩, fun ⟨V, hV⟩ ↦ hV ▸ V.property.2⟩

/-- For every $n \ge 1$, the determinant homomorphism $\det : \mathrm{U}(n) \to^* S^1$ is
surjective. -/
theorem unitaryDetHom_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (unitaryDetHom n) := by
  intro z
  let i0 : Fin n := ⟨0, hn⟩
  refine ⟨TauCeti.unitaryTorusHom (Fin n) (Function.update 1 i0 z), Circle.ext ?_⟩
  simp only [coe_unitaryDetHom, TauCeti.coe_unitaryTorusHom, det_diagonal]
  rw [Finset.prod_eq_single i0]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i0) h

/-- The rank-one special unitary group $\mathrm{SU}(1)$ is trivial. -/
instance specialUnitaryOneUnique : Unique (specialUnitaryGroup (Fin 1) ℂ) where
  default := 1
  uniq U := Subtype.ext <| Matrix.ext fun i j ↦ by
    fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one] using U.property.2

/-- The canonical isomorphism between $1 \times 1$ quaternionic unitary matrices and unit
quaternions. -/
def compactSymplecticOneEquivUnitaryQuat :
    unitary (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) ≃* unitary ℍ[ℝ] where
  toFun U := ⟨U.val 0 0, by
    have h1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℍ[ℝ] ↦ M 0 0) U.property.1
    have h2 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℍ[ℝ] ↦ M 0 0) U.property.2
    simp only [Matrix.mul_apply, Fin.sum_univ_one, star_apply, Matrix.one_apply_eq] at h1 h2
    exact ⟨h1, h2⟩⟩
  invFun q := ⟨diagonal fun _ ↦ (q : ℍ[ℝ]),
    diagonal_mem_unitary.mpr (Pi.const_mem_unitary_iff.mpr q.property)⟩
  left_inv U := Subtype.ext <| Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp
  right_inv q := Subtype.ext <| by simp
  map_mul' U V := Subtype.ext <| by simp [Matrix.mul_apply]

/-- The rank-one compact symplectic group $\mathrm{Sp}(1) = \mathrm{U}(M_1(\mathbb{H}))$ is
canonically isomorphic to $\mathrm{SU}(2)$, lifting
`Quaternion.unitaryEquivSpecialUnitaryGroup`. -/
noncomputable def compactSymplecticOneMulEquivSU2 :
    unitary (Matrix (Fin 1) (Fin 1) ℍ[ℝ]) ≃* specialUnitaryGroup (Fin 2) ℂ :=
  compactSymplecticOneEquivUnitaryQuat.trans Quaternion.unitaryEquivSpecialUnitaryGroup

/-- Evaluation of `Matrix.compactSymplecticOneMulEquivSU2` via `Quaternion.toComplexMatrix`. -/
@[simp, grind =]
theorem coe_compactSymplecticOneMulEquivSU2_apply
    (U : unitary (Matrix (Fin 1) (Fin 1) ℍ[ℝ])) :
    (compactSymplecticOneMulEquivSU2 U : Matrix (Fin 2) (Fin 2) ℂ) =
      Quaternion.toComplexMatrix (U.val 0 0) := by
  change (Quaternion.unitaryEquivSpecialUnitaryGroup
    (compactSymplecticOneEquivUnitaryQuat U) : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [Quaternion.coe_unitaryEquivSpecialUnitaryGroup_apply]
  rfl

/-- Inverse evaluation of `Matrix.compactSymplecticOneMulEquivSU2` at $(0, 0)$. -/
theorem coe_compactSymplecticOneMulEquivSU2_symm_apply
    (M : specialUnitaryGroup (Fin 2) ℂ) :
    Quaternion.toComplexMatrix ((compactSymplecticOneMulEquivSU2.symm M).val 0 0) =
      (M : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := congrArg (fun X : specialUnitaryGroup (Fin 2) ℂ ↦ (X : Matrix (Fin 2) (Fin 2) ℂ))
    (compactSymplecticOneMulEquivSU2.apply_symm_apply M)
  simpa only [coe_compactSymplecticOneMulEquivSU2_apply] using h

end DeterminantAndBaseCases

/-! ### Maximal tori of `U(n)`, `SU(n)`, and `Sp(n)` -/

section MaximalTori

/-- The canonical maximal torus of $\mathrm{U}(n)$: diagonal unitary matrices
(reusing `TauCeti.unitaryTorus`). -/
noncomputable def unitaryMaximalTorus (n : ℕ) : Subgroup (unitaryGroup (Fin n) ℂ) :=
  TauCeti.unitaryTorus (Fin n)

/-- Unfolding equality identifying `Matrix.unitaryMaximalTorus` with `TauCeti.unitaryTorus`. -/
theorem unitaryMaximalTorus_def (n : ℕ) :
    unitaryMaximalTorus n = TauCeti.unitaryTorus (Fin n) :=
  rfl

/-- Membership in `Matrix.unitaryMaximalTorus n` is equivalent to diagonality. -/
@[simp, grind =]
theorem mem_unitaryMaximalTorus_iff {n : ℕ} {U : unitaryGroup (Fin n) ℂ} :
    U ∈ unitaryMaximalTorus n ↔ (U : Matrix (Fin n) (Fin n) ℂ).IsDiag :=
  TauCeti.mem_unitaryTorus_iff

/-- Explicit group isomorphism $(S^1)^n \simeq^* T_{\mathrm{U}(n)}$ parametrizing the maximal
torus of $\mathrm{U}(n)$. -/
noncomputable def unitaryMaximalTorusMulEquiv (n : ℕ) :
    (Fin n → Circle) ≃* unitaryMaximalTorus n :=
  MulEquiv.ofBijective
    ((TauCeti.unitaryTorusHom (Fin n)).codRestrict (unitaryMaximalTorus n)
      TauCeti.unitaryTorusHom_mem_unitaryTorus)
    ⟨fun _ _ h ↦ TauCeti.unitaryTorusHom_injective (congrArg Subtype.val h),
      fun U ↦ by
        obtain ⟨z, hz⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp U.property
        exact ⟨z, Subtype.ext hz⟩⟩

/-- Matrix evaluation of `Matrix.unitaryMaximalTorusMulEquiv`. -/
@[simp, grind =]
theorem coe_unitaryMaximalTorusMulEquiv_apply {n : ℕ} (z : Fin n → Circle) :
    ((unitaryMaximalTorusMulEquiv n z : unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      diagonal fun i ↦ (z i : ℂ) :=
  TauCeti.coe_unitaryTorusHom z

/-- The canonical maximal torus of $\mathrm{SU}(n)$: diagonal special unitary matrices. -/
noncomputable def specialUnitaryMaximalTorus (n : ℕ) :
    Subgroup (specialUnitaryGroup (Fin n) ℂ) :=
  (unitaryMaximalTorus n).comap (specialUnitaryInclUnitary n)

/-- Unfolding definition of `Matrix.specialUnitaryMaximalTorus`. -/
theorem specialUnitaryMaximalTorus_def (n : ℕ) :
    specialUnitaryMaximalTorus n =
      (unitaryMaximalTorus n).comap (specialUnitaryInclUnitary n) :=
  rfl

/-- A matrix in $\mathrm{SU}(n)$ lies in the maximal torus if and only if it is diagonal. -/
@[simp, grind =]
theorem mem_specialUnitaryMaximalTorus_iff {n : ℕ} {U : specialUnitaryGroup (Fin n) ℂ} :
    U ∈ specialUnitaryMaximalTorus n ↔ (U : Matrix (Fin n) (Fin n) ℂ).IsDiag := by
  simp [specialUnitaryMaximalTorus]

/-- Parametrization of `Matrix.specialUnitaryMaximalTorus n` by circle tuples of product $1$. -/
theorem mem_specialUnitaryMaximalTorus_iff_exists_prod_eq_one {n : ℕ}
    {U : specialUnitaryGroup (Fin n) ℂ} :
    U ∈ specialUnitaryMaximalTorus n ↔
      ∃ d : Fin n → Circle,
        (∏ i, d i = 1) ∧ (U : Matrix (Fin n) (Fin n) ℂ) = diagonal fun i ↦ (d i : ℂ) := by
  constructor
  · intro hU
    obtain ⟨d, hd⟩ := TauCeti.mem_unitaryTorus_iff_exists_unitaryTorusHom.mp
      (show specialUnitaryInclUnitary n U ∈ TauCeti.unitaryTorus (Fin n) from hU)
    have hmat : (U : Matrix (Fin n) (Fin n) ℂ) = diagonal fun i ↦ (d i : ℂ) := by
      simpa [TauCeti.coe_unitaryTorusHom] using (congrArg Subtype.val hd).symm
    refine ⟨d, Circle.ext ?_, hmat⟩
    have hdet : (U : Matrix (Fin n) (Fin n) ℂ).det = 1 := U.property.2
    rw [hmat, det_diagonal] at hdet
    exact (map_prod Circle.coeHom d Finset.univ).trans hdet
  · rintro ⟨d, _, hmat⟩
    rw [mem_specialUnitaryMaximalTorus_iff, hmat]
    exact isDiag_diagonal _

/-- `Quaternion.ofComplex` preserves `star` (complex conjugation maps to quaternion
conjugation). -/
theorem quaternion_ofComplex_star (z : ℂ) :
    Quaternion.ofComplex (star z) = star (Quaternion.ofComplex z) := by
  ext <;> simp

/-- A point of `Circle` embeds via `Quaternion.ofComplex` into `unitary ℍ[ℝ]`. -/
theorem quaternion_ofComplex_mem_unitary (z : Circle) :
    Quaternion.ofComplex (z : ℂ) ∈ unitary ℍ[ℝ] := by
  have hz := z.coe_mem_unitary
  rw [Unitary.mem_iff] at hz ⊢
  constructor <;> rw [← quaternion_ofComplex_star, ← map_mul]
  · rw [hz.1, map_one]
  · rw [hz.2, map_one]

/-- The diagonal circle-tuple homomorphism
`(Fin n → Circle) →* unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])` sending $z \mapsto \mathrm{diag}(z_i)$
inside the standard complex subfield $\mathbb{C} \hookrightarrow \mathbb{H}$. -/
noncomputable def compactSymplecticTorusHom (n : ℕ) :
    (Fin n → Circle) →* unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) where
  toFun z := ⟨diagonal fun i ↦ Quaternion.ofComplex (z i : ℂ),
    diagonal_mem_unitary.mpr <| Pi.mem_unitary_iff.mpr fun i ↦
      quaternion_ofComplex_mem_unitary (z i)⟩
  map_one' := Subtype.ext <| by simp
  map_mul' z w := Subtype.ext <| by simp [diagonal_mul_diagonal]

/-- Matrix evaluation of `Matrix.compactSymplecticTorusHom`. -/
@[simp, grind =]
theorem coe_compactSymplecticTorusHom {n : ℕ} (z : Fin n → Circle) :
    (compactSymplecticTorusHom n z).val = diagonal fun i ↦ Quaternion.ofComplex (z i : ℂ) :=
  rfl

/-- `Matrix.compactSymplecticTorusHom n` is injective. -/
theorem compactSymplecticTorusHom_injective (n : ℕ) :
    Function.Injective (compactSymplecticTorusHom n) := by
  intro z w h
  funext i
  have hi := congrFun (congrFun (congrArg Subtype.val h) i) i
  simp only [coe_compactSymplecticTorusHom, diagonal_apply_eq] at hi
  exact Circle.ext <| Complex.ext (congrArg QuaternionAlgebra.re hi)
    (congrArg QuaternionAlgebra.imI hi)

/-- The canonical maximal torus of the compact symplectic group $\mathrm{Sp}(n)$: diagonal
matrices with entries in $S^1 \subset \mathbb{C} \hookrightarrow \mathbb{H}$. -/
noncomputable def compactSymplecticMaximalTorus (n : ℕ) :
    Subgroup (unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :=
  (compactSymplecticTorusHom n).range

/-- Unfolding definition of `Matrix.compactSymplecticMaximalTorus`. -/
theorem compactSymplecticMaximalTorus_def (n : ℕ) :
    compactSymplecticMaximalTorus n = (compactSymplecticTorusHom n).range :=
  rfl

/-- Membership characterization for `Matrix.compactSymplecticMaximalTorus n`. -/
@[simp, grind =]
theorem mem_compactSymplecticMaximalTorus_iff {n : ℕ}
    {U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])} :
    U ∈ compactSymplecticMaximalTorus n ↔
      ∃ z : Fin n → Circle, compactSymplecticTorusHom n z = U :=
  MonoidHom.mem_range

/-- Explicit group isomorphism $(S^1)^n \simeq^* T_{\mathrm{Sp}(n)}$ parametrizing the maximal
torus of $\mathrm{Sp}(n)$. -/
noncomputable def compactSymplecticMaximalTorusMulEquiv (n : ℕ) :
    (Fin n → Circle) ≃* compactSymplecticMaximalTorus n :=
  MulEquiv.ofBijective
    ((compactSymplecticTorusHom n).codRestrict (compactSymplecticMaximalTorus n)
      fun z ↦ ⟨z, rfl⟩)
    ⟨fun _ _ h ↦ compactSymplecticTorusHom_injective n (congrArg Subtype.val h),
      fun U ↦ by
        obtain ⟨z, hz⟩ := mem_compactSymplecticMaximalTorus_iff.mp U.property
        exact ⟨z, Subtype.ext hz⟩⟩

/-- Matrix evaluation of `Matrix.compactSymplecticMaximalTorusMulEquiv`. -/
@[simp, grind =]
theorem coe_compactSymplecticMaximalTorusMulEquiv_apply {n : ℕ} (z : Fin n → Circle) :
    ((compactSymplecticMaximalTorusMulEquiv n z :
        unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]))).val =
      diagonal fun i ↦ Quaternion.ofComplex (z i : ℂ) :=
  rfl

end MaximalTori

/-! ### Weyl group actions on the maximal tori -/

section WeylActions

/-- Conjugating a diagonal unitary matrix in $\mathrm{U}(n)$ by the permutation matrix
`Matrix.permutationUnitary σ` permutes the diagonal entries by `σ⁻¹`. -/
theorem unitaryPermConj_torus {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → Circle) :
    permutationUnitary σ * TauCeti.unitaryTorusHom (Fin n) z * (permutationUnitary σ)⁻¹ =
      TauCeti.unitaryTorusHom (Fin n) fun i ↦ z (σ.symm i) := by
  have h := TauCeti.unitaryTorusNormalizer_mul_unitaryTorusHom_mul_inv
    ⟨permutationUnitary σ, TauCeti.permutationUnitary_mem_normalizer σ⟩ z
  simpa only [TauCeti.unitaryTorusNormalizerPerm_permutationUnitary] using h

/-- A sign-adjusted permutation matrix in $\mathrm{SU}(n)$ for any $\sigma \in S_n$: if $n = 0$
it is the unique $0 \times 0$ matrix; if $n \ge 1$, the row-$0$ entry is scaled by
$\mathrm{sign}(\sigma) \in \{\pm 1\}$ so that the determinant equals $1$. -/
noncomputable def specialUnitaryPermMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    specialUnitaryGroup (Fin n) ℂ :=
  if hn : n = 0 then
    ⟨(permutationUnitary (R := ℂ) σ : Matrix (Fin n) (Fin n) ℂ), by
      subst hn
      exact mem_specialUnitaryGroup_iff.mpr ⟨(permutationUnitary σ).property, det_isEmpty⟩⟩
  else
    let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let s : Circle := if Equiv.Perm.sign σ = 1 then 1 else -1
    let D : unitaryGroup (Fin n) ℂ :=
      TauCeti.unitaryTorusHom (Fin n) (Function.update 1 i0 s)
    let M : unitaryGroup (Fin n) ℂ := D * permutationUnitary σ
    ⟨M.val, mem_specialUnitaryGroup_iff.mpr ⟨M.property, by
      have hdetD : (D : Matrix (Fin n) (Fin n) ℂ).det = (s : ℂ) := by
        simp only [D, TauCeti.coe_unitaryTorusHom, det_diagonal]
        rw [Finset.prod_eq_single i0]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i0) h
      have hdetP : (permutationUnitary (R := ℂ) σ : Matrix (Fin n) (Fin n) ℂ).det =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
        rw [coe_permutationUnitary, det_permutation, Equiv.Perm.sign_inv]
      have hprod : (s : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [s, hsign]
      simp only [M, UnitaryGroup.mul_val, det_mul, hdetD, hdetP, hprod]⟩⟩

/-- Conjugating a diagonal matrix in $\mathrm{SU}(n)$ by `Matrix.specialUnitaryPermMatrix σ`
permutes its diagonal entries by `σ⁻¹`, realizing the Weyl group $S_n$ inside $\mathrm{SU}(n)$. -/
theorem specialUnitaryPermConj_torus {n : ℕ} (σ : Equiv.Perm (Fin n))
    (U : specialUnitaryGroup (Fin n) ℂ) (z : Fin n → Circle)
    (hU : (U : Matrix (Fin n) (Fin n) ℂ) = diagonal fun i ↦ (z i : ℂ)) :
    ((specialUnitaryPermMatrix σ * U * (specialUnitaryPermMatrix σ)⁻¹ :
        specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      diagonal fun i ↦ (z (σ.symm i) : ℂ) := by
  have hU_eq : specialUnitaryInclUnitary n U = TauCeti.unitaryTorusHom (Fin n) z :=
    Subtype.ext
      (by simpa only [coe_specialUnitaryInclUnitary, TauCeti.coe_unitaryTorusHom] using hU)
  by_cases hn : n = 0
  · subst hn; ext i; exact Fin.elim0 i
  · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let s : Circle := if Equiv.Perm.sign σ = 1 then 1 else -1
    let D : unitaryGroup (Fin n) ℂ :=
      TauCeti.unitaryTorusHom (Fin n) (Function.update 1 i0 s)
    have hM : specialUnitaryInclUnitary n (specialUnitaryPermMatrix σ) =
        D * permutationUnitary σ :=
      Subtype.ext (by simp [specialUnitaryPermMatrix, hn, D, s, i0])
    have h1 : specialUnitaryInclUnitary n
        (specialUnitaryPermMatrix σ * U * (specialUnitaryPermMatrix σ)⁻¹) =
        D * (permutationUnitary σ * TauCeti.unitaryTorusHom (Fin n) z *
          (permutationUnitary σ)⁻¹) * D⁻¹ := by
      simp only [map_mul, map_inv, hM, hU_eq]; group
    have hLHS := congrArg Subtype.val h1
    rw [unitaryPermConj_torus σ z] at hLHS
    have hDcomm :
        D * TauCeti.unitaryTorusHom (Fin n) (fun i ↦ z (σ.symm i)) * D⁻¹ =
          TauCeti.unitaryTorusHom (Fin n) (fun i ↦ z (σ.symm i)) := by
      dsimp only [D]
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1; funext i; simp [mul_comm]
    rw [hDcomm] at hLHS
    exact hLHS.trans (TauCeti.coe_unitaryTorusHom _)

/-- Permutation matrices in the compact symplectic group $\mathrm{Sp}(n)$: the permutation matrix
of $\sigma^{-1}$ with entries in $\mathbb{H}$. -/
def compactSymplecticPermUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  ⟨σ⁻¹.permMatrix ℍ[ℝ], by
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_permMatrix, inv_inv,
      ← permMatrix_mul, ← permMatrix_mul, mul_inv_cancel, inv_mul_cancel, permMatrix_one]
    exact ⟨rfl, rfl⟩⟩

/-- Matrix evaluation of `Matrix.compactSymplecticPermUnitary`. -/
@[simp, grind =]
theorem coe_compactSymplecticPermUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (compactSymplecticPermUnitary σ).val = σ⁻¹.permMatrix ℍ[ℝ] :=
  rfl

/-- Conjugating a maximal-torus element of $\mathrm{Sp}(n)$ by a permutation matrix permutes its
diagonal entries by $\sigma^{-1}$. -/
theorem compactSymplecticPermConj_torus {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Fin n → Circle) :
    compactSymplecticPermUnitary σ * compactSymplecticTorusHom n z *
        (compactSymplecticPermUnitary σ)⁻¹ =
      compactSymplecticTorusHom n fun i ↦ z (σ.symm i) := by
  apply Subtype.ext
  have hinv : ((compactSymplecticPermUnitary σ)⁻¹).val = σ.permMatrix ℍ[ℝ] := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star, coe_compactSymplecticPermUnitary,
      star_eq_conjTranspose, conjTranspose_permMatrix, inv_inv]
  change (compactSymplecticPermUnitary σ).val * (compactSymplecticTorusHom n z).val *
      ((compactSymplecticPermUnitary σ)⁻¹).val = _
  rw [coe_compactSymplecticPermUnitary, coe_compactSymplecticTorusHom, hinv]
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single (σ.symm i)]
  · by_cases hij : i = j
    · subst hij; simp [Equiv.Perm.inv_def]
    · simp [hij]
  · intro x _ hx
    simp [Equiv.Perm.inv_def, Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The diagonal quaternionic unitary matrix in $\mathrm{Sp}(n)$ with $j \in \mathbb{H}$ at
coordinate $k$ and $1$ elsewhere. -/
noncomputable def compactSymplecticSignFlip {n : ℕ} (k : Fin n) :
    unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  ⟨diagonal (Function.update (1 : Fin n → ℍ[ℝ]) k (TauCeti.Quaternion.jUnit : ℍ[ℝ])), by
    rw [diagonal_update_one_mem_unitary_iff, Unitary.mem_iff, TauCeti.Quaternion.coe_jUnit]
    constructor <;> ext <;> simp⟩

/-- Matrix evaluation of `Matrix.compactSymplecticSignFlip`. -/
@[simp, grind =]
theorem coe_compactSymplecticSignFlip {n : ℕ} (k : Fin n) :
    (compactSymplecticSignFlip k).val =
      diagonal (Function.update (1 : Fin n → ℍ[ℝ]) k (TauCeti.Quaternion.jUnit : ℍ[ℝ])) :=
  rfl

/-- Conjugating a maximal-torus element of $\mathrm{Sp}(n)$ by `Matrix.compactSymplecticSignFlip k`
inverts its $k$-th circle coordinate and fixes all other coordinates, realizing the sign-change
reflections of the type-$C_n$ Weyl group $(\mathbb{Z}/2)^n \rtimes S_n$. -/
theorem compactSymplecticSignConj_torus {n : ℕ} (k : Fin n) (z : Fin n → Circle) :
    compactSymplecticSignFlip k * compactSymplecticTorusHom n z *
        (compactSymplecticSignFlip k)⁻¹ =
      compactSymplecticTorusHom n (Function.update z k (z k)⁻¹) := by
  have hj_star : star (TauCeti.Quaternion.jUnit : ℍ[ℝ]) =
      ((TauCeti.Quaternion.jUnit⁻¹ : ℍ[ℝ]ˣ) : ℍ[ℝ]) := by
    rw [TauCeti.Quaternion.coe_jUnit, TauCeti.Quaternion.coe_inv_jUnit]
    ext <;> simp
  apply Subtype.ext
  change (compactSymplecticSignFlip k).val * (compactSymplecticTorusHom n z).val *
      ((compactSymplecticSignFlip k)⁻¹).val = _
  rw [← Unitary.star_eq_inv, Unitary.coe_star, coe_compactSymplecticSignFlip,
    coe_compactSymplecticTorusHom, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hik : i = k
  · subst hik
    simp only [Function.update_self, Pi.star_apply, hj_star]
    rw [← TauCeti.Quaternion.ofComplex_conjAe (z i : ℂ), Complex.conjAe_coe,
      ← Circle.coe_inv_eq_conj]
  · simp [Function.update_of_ne hik]

end WeylActions

/-! ### Simultaneous conjugacy into maximal tori -/

section SimultaneousConjugacyClassical

/-- **Borel simultaneous-conjugacy theorem for $\mathrm{U}(n)$**: every commutative subgroup of
`Matrix.unitaryGroup (Fin n) ℂ` is simultaneously conjugate into the diagonal maximal torus. -/
theorem isSimultaneouslyConjugateToTorus_unitaryGroup (n : ℕ) :
    Group.IsSimultaneouslyConjugateToTorus (unitaryMaximalTorus n) := by
  intro H hcomm
  have : IsMulCommutative H := ⟨⟨fun a b ↦ Subtype.ext (hcomm a.val a.property b.val b.property)⟩⟩
  obtain ⟨u, hu⟩ := TauCeti.exists_map_conj_le_unitaryTorus (H := H)
  exact ⟨u, fun h hh ↦ hu ⟨h, hh, rfl⟩⟩

/-- **Borel simultaneous-conjugacy theorem for $\mathrm{SU}(n)$**: every commutative subgroup of
`Matrix.specialUnitaryGroup (Fin n) ℂ` is simultaneously conjugate into the diagonal maximal
torus. -/
theorem isSimultaneouslyConjugateToTorus_specialUnitaryGroup (n : ℕ) :
    Group.IsSimultaneouslyConjugateToTorus (specialUnitaryMaximalTorus n) := by
  intro H hcomm
  let H' : Subgroup (unitaryGroup (Fin n) ℂ) := H.map (specialUnitaryInclUnitary n)
  have hcomm' : ∀ a ∈ H', ∀ b ∈ H', a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    simpa only [← map_mul] using congrArg (specialUnitaryInclUnitary n) (hcomm a ha b hb)
  obtain ⟨U, hU⟩ := isSimultaneouslyConjugateToTorus_unitaryGroup n H' hcomm'
  obtain ⟨c, hc⟩ := exists_circle_smul_mem_specialUnitaryGroup U
  let g : specialUnitaryGroup (Fin n) ℂ := ⟨(c : ℂ) • (U : Matrix (Fin n) (Fin n) ℂ), hc⟩
  refine ⟨g, fun h hh ↦ ?_⟩
  have hdiag : ((U * specialUnitaryInclUnitary n h * U⁻¹ : unitaryGroup (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ).IsDiag :=
    mem_unitaryMaximalTorus_iff.mp (hU (specialUnitaryInclUnitary n h) ⟨h, hh, rfl⟩)
  rw [mem_specialUnitaryMaximalTorus_iff]
  have hcmul : star (c : ℂ) * (c : ℂ) = 1 := c.coe_mem_unitary.1
  have hcoe : ((g * h * g⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ((U * specialUnitaryInclUnitary n h * U⁻¹ : unitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) := by
    change (g : Matrix (Fin n) (Fin n) ℂ) * (h : Matrix (Fin n) (Fin n) ℂ) *
        star (g : Matrix (Fin n) (Fin n) ℂ) =
      (U : Matrix (Fin n) (Fin n) ℂ) * (h : Matrix (Fin n) (Fin n) ℂ) *
        star (U : Matrix (Fin n) (Fin n) ℂ)
    simp only [g, star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcmul, one_smul]
  rw [hcoe]
  exact hdiag

/-- **Simultaneous conjugacy for $\mathrm{Sp}(1)$**: every commutative subgroup of
$\mathrm{Sp}(1) = \mathrm{U}(M_1(\mathbb{H}))$ is simultaneously conjugate into its maximal
torus $S^1 \subset \mathbb{C} \hookrightarrow \mathbb{H}$. -/
theorem isSimultaneouslyConjugateToTorus_compactSymplecticOne :
    Group.IsSimultaneouslyConjugateToTorus (compactSymplecticMaximalTorus 1) := by
  have hmap :
      (specialUnitaryMaximalTorus 2).map compactSymplecticOneMulEquivSU2.symm.toMonoidHom =
        compactSymplecticMaximalTorus 1 := by
    ext U
    constructor
    · rintro ⟨M, hM, rfl⟩
      rw [mem_compactSymplecticMaximalTorus_iff]
      obtain ⟨d, hd_prod, hd_mat⟩ :=
        mem_specialUnitaryMaximalTorus_iff_exists_prod_eq_one.mp hM
      refine ⟨fun _ ↦ d 0, compactSymplecticOneMulEquivSU2.injective ?_⟩
      change compactSymplecticOneMulEquivSU2 (compactSymplecticTorusHom 1 fun _ ↦ d 0) =
        compactSymplecticOneMulEquivSU2 (compactSymplecticOneMulEquivSU2.symm M)
      rw [compactSymplecticOneMulEquivSU2.apply_symm_apply]
      apply Subtype.ext
      rw [coe_compactSymplecticOneMulEquivSU2_apply, coe_compactSymplecticTorusHom,
        diagonal_apply_eq, hd_mat, Quaternion.toComplexMatrix_apply]
      have hd1 : d 1 = (d 0)⁻¹ := by
        rw [Fin.prod_univ_two] at hd_prod
        exact eq_inv_of_mul_eq_one_right hd_prod
      ext a b
      fin_cases a <;> fin_cases b
      · simp
      · simp
      · simp
      · simp only [Fin.mk_one, diagonal_apply_eq, hd1, Circle.coe_inv_eq_conj]
        apply Complex.ext <;> simp
    · intro hU
      obtain ⟨z, rfl⟩ := mem_compactSymplecticMaximalTorus_iff.mp hU
      refine ⟨compactSymplecticOneMulEquivSU2 (compactSymplecticTorusHom 1 z), ?_,
        compactSymplecticOneMulEquivSU2.symm_apply_apply _⟩
      change compactSymplecticOneMulEquivSU2 (compactSymplecticTorusHom 1 z) ∈
        specialUnitaryMaximalTorus 2
      rw [mem_specialUnitaryMaximalTorus_iff, coe_compactSymplecticOneMulEquivSU2_apply,
        coe_compactSymplecticTorusHom, diagonal_apply_eq, Quaternion.toComplexMatrix_apply]
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · simp
      · simp
      · exact (hab rfl).elim
  exact (isSimultaneouslyConjugateToTorus_specialUnitaryGroup 2).congr
    compactSymplecticOneMulEquivSU2.symm hmap

section CompactSymplecticGeneral

/-- Real-linear embedding of `Matrix (Fin n) (Fin n) ℍ[ℝ]` into
`Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ` replacing each quaternionic entry $q$ by its
$2 \times 2$ complex block `Quaternion.toComplexMatrix q`. -/
private noncomputable def quatMatToComplexBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ :=
  Matrix.of fun p q ↦ Quaternion.toComplexMatrix (M p.1 q.1) p.2 q.2

private theorem quatMatToComplexBlock_one (n : ℕ) :
    quatMatToComplexBlock (1 : Matrix (Fin n) (Fin n) ℍ[ℝ]) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    simp [quatMatToComplexBlock, Matrix.one_apply]
  · simp [quatMatToComplexBlock, Matrix.one_apply, hij]

private theorem quatMatToComplexBlock_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    quatMatToComplexBlock (A * B) = quatMatToComplexBlock A * quatMatToComplexBlock B := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [quatMatToComplexBlock, Matrix.of_apply, Matrix.mul_apply, map_sum,
    Fintype.sum_prod_type, Matrix.sum_apply, map_mul]

private theorem quatMatToComplexBlock_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    quatMatToComplexBlock (star A) = star (quatMatToComplexBlock A) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [quatMatToComplexBlock, Matrix.of_apply, star_apply, map_star]

private theorem quatMatToComplexBlock_mem_unitary {n : ℕ}
    (U : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    quatMatToComplexBlock U.val ∈ unitaryGroup (Fin n × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', ← quatMatToComplexBlock_star, ← quatMatToComplexBlock_mul,
    U.property.1, quatMatToComplexBlock_one]

/-- Every commuting family of quaternionic unitary matrices in $\mathrm{Sp}(n + 1)$ admits a
common unit right eigenvector $v \in \mathbb{H}^{n+1}$ whose eigenvalues all lie in
$S^1 \subset \mathbb{C} \hookrightarrow \mathbb{H}$. -/
private theorem exists_joint_quat_eigenvector {n : ℕ}
    (H : Subgroup (unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ])))
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) :
    ∃ v : Fin (n + 1) → ℍ[ℝ], star v ⬝ᵥ v = 1 ∧
      ∀ h ∈ H, ∃ z : Circle, h.val *ᵥ v = fun i ↦ v i * Quaternion.ofComplex (z : ℂ) := by
  classical
  let φ : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) →*
      unitaryGroup (Fin (n + 1) × Fin 2) ℂ :=
    { toFun := fun U ↦ ⟨quatMatToComplexBlock U.val, quatMatToComplexBlock_mem_unitary U⟩
      map_one' := Subtype.ext (quatMatToComplexBlock_one (n + 1))
      map_mul' := fun A B ↦ Subtype.ext (quatMatToComplexBlock_mul A.val B.val) }
  have hC : Pairwise (fun a b : H ↦
      Commute (quatMatToComplexBlock a.val.val) (quatMatToComplexBlock b.val.val)) := by
    intro a b _
    rw [Commute, SemiconjBy, ← quatMatToComplexBlock_mul, ← quatMatToComplexBlock_mul]
    exact congrArg (fun x : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) ↦
      quatMatToComplexBlock x.val) (hcomm a.val a.property b.val b.property)
  obtain ⟨U, hU, d, hd⟩ := TauCeti.exists_mem_unitaryGroup_forall_star_mul_mul_eq_diagonal
    (fun a : H ↦ quatMatToComplexBlock a.val.val)
    (fun a ↦ Unitary.coe_isStarNormal (φ a.val)) hC
  let p0 : Fin (n + 1) × Fin 2 := (0, 0)
  let w : Fin (n + 1) × Fin 2 → ℂ := fun p ↦ U p p0
  have hw_norm : ∑ p : Fin (n + 1) × Fin 2, Complex.normSq (w p) = 1 := by
    have h1 := congrFun (congrFun (mem_unitaryGroup_iff'.mp hU) p0) p0
    simp only [Matrix.mul_apply, star_apply, Complex.star_def, Matrix.one_apply_eq] at h1
    rw [← Complex.ofReal_inj, Complex.ofReal_sum, Complex.ofReal_one]
    simpa only [w, Complex.normSq_eq_conj_mul_self] using h1
  have hw_eig : ∀ (a : H), quatMatToComplexBlock a.val.val *ᵥ w = d a p0 • w := by
    intro a
    have hUa : quatMatToComplexBlock a.val.val * U = U * diagonal (d a) := by
      calc quatMatToComplexBlock a.val.val * U
          = (U * star U) * quatMatToComplexBlock a.val.val * U := by
            rw [mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
        _ = U * (star U * quatMatToComplexBlock a.val.val * U) := by
            simp only [Matrix.mul_assoc]
        _ = U * diagonal (d a) := by rw [hd a]
    funext p
    have hp := congrFun (congrFun hUa p) p0
    simpa only [Matrix.mul_apply, mulVec, dotProduct, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul, w,
      mul_comm (U p p0)] using hp
  have hd_unit : ∀ (a : H), ‖d a p0‖ = 1 := by
    intro a
    have hsq : Complex.normSq (d a p0) = 1 := by
      have hLHS : ∑ p, Complex.normSq ((quatMatToComplexBlock a.val.val *ᵥ w) p) = 1 := by
        have hmul : star (quatMatToComplexBlock a.val.val *ᵥ w) ⬝ᵥ
            (quatMatToComplexBlock a.val.val *ᵥ w) = star w ⬝ᵥ w := by
          rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose,
            (mem_unitaryGroup_iff'.mp (quatMatToComplexBlock_mem_unitary a.val)), vecMul_one]
        have hLHS' : ((∑ p, Complex.normSq ((quatMatToComplexBlock a.val.val *ᵥ w) p) : ℝ) : ℂ) =
            ((∑ p, Complex.normSq (w p) : ℝ) : ℂ) := by
          simpa only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
            Complex.normSq_eq_conj_mul_self] using hmul
        rw [Complex.ofReal_inj.mp hLHS', hw_norm]
      rw [hw_eig a] at hLHS
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum, hw_norm, mul_one] at hLHS
      exact hLHS
    rw [Complex.norm_def, hsq, Real.sqrt_one]
  let v : Fin (n + 1) → ℍ[ℝ] := fun i ↦
    Quaternion.ofComplex (w (i, 0)) +
      (⟨0, 0, -1, 0⟩ : ℍ[ℝ]) * Quaternion.ofComplex (w (i, 1))
  have hq_norm : ∀ i, Quaternion.normSq (v i) =
      Complex.normSq (w (i, 0)) + Complex.normSq (w (i, 1)) := by
    intro i
    simp only [v, Quaternion.normSq_def', Complex.normSq_apply, QuaternionAlgebra.re_add,
      QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul, Quaternion.coe_ofComplex, Quaternion.re_coeComplex,
      Quaternion.imI_coeComplex, Quaternion.imJ_coeComplex, Quaternion.imK_coeComplex]
    ring
  have hv_norm : star v ⬝ᵥ v = 1 := by
    rw [TauCeti.star_dotProduct_self_quaternion]
    have hsum : ∑ i : Fin (n + 1), Quaternion.normSq (v i) = 1 := by
      simp_rw [hq_norm]
      rw [← hw_norm, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two]
    rw [hsum]
    simp
  have hmul_entry : ∀ (q : ℍ[ℝ]) (c0 c1 : ℂ),
      q * (Quaternion.ofComplex c0 + (⟨0, 0, -1, 0⟩ : ℍ[ℝ]) * Quaternion.ofComplex c1) =
        Quaternion.ofComplex
          (Quaternion.toComplexMatrix q 0 0 * c0 + Quaternion.toComplexMatrix q 0 1 * c1) +
        (⟨0, 0, -1, 0⟩ : ℍ[ℝ]) * Quaternion.ofComplex
          (Quaternion.toComplexMatrix q 1 0 * c0 + Quaternion.toComplexMatrix q 1 1 * c1) := by
    intro q c0 c1
    rw [Quaternion.toComplexMatrix_apply]
    ext <;> simp <;> ring
  refine ⟨v, hv_norm, fun h hh ↦
    ⟨⟨d ⟨h, hh⟩ p0, mem_sphere_zero_iff_norm.mpr (hd_unit ⟨h, hh⟩)⟩, ?_⟩⟩
  funext i
  have he0 := congrFun (hw_eig ⟨h, hh⟩) (i, 0)
  have he1 := congrFun (hw_eig ⟨h, hh⟩) (i, 1)
  simp only [mulVec, dotProduct, quatMatToComplexBlock, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at he0 he1
  have hsum_v : (h.val *ᵥ v) i =
      Quaternion.ofComplex (∑ k : Fin (n + 1),
        (Quaternion.toComplexMatrix (h.val i k) 0 0 * w (k, 0) +
         Quaternion.toComplexMatrix (h.val i k) 0 1 * w (k, 1))) +
      (⟨0, 0, -1, 0⟩ : ℍ[ℝ]) * Quaternion.ofComplex (∑ k : Fin (n + 1),
        (Quaternion.toComplexMatrix (h.val i k) 1 0 * w (k, 0) +
         Quaternion.toComplexMatrix (h.val i k) 1 1 * w (k, 1))) := by
    simp only [mulVec, dotProduct, v, hmul_entry, Finset.sum_add_distrib, ← map_sum,
      ← Finset.mul_sum]
  rw [hsum_v, he0, he1]
  simp only [v, add_mul, mul_assoc, ← map_mul, mul_comm (w (i, 0)), mul_comm (w (i, 1))]

/-- **Borel simultaneous-conjugacy theorem for $\mathrm{Sp}(n)$**: for every $n \in \mathbb{N}$,
every commutative subgroup of $\mathrm{Sp}(n) = \mathrm{U}(M_n(\mathbb{H}))$ is simultaneously
conjugate into the canonical maximal torus $T_{\mathrm{Sp}(n)} \cong (S^1)^n$. -/
theorem isSimultaneouslyConjugateToTorus_compactSymplectic (n : ℕ) :
    Group.IsSimultaneouslyConjugateToTorus (compactSymplecticMaximalTorus n) := by
  induction n with
  | zero =>
    intro H _
    refine ⟨1, fun h _ ↦ ⟨Fin.elim0, Subtype.ext (Matrix.ext fun i ↦ Fin.elim0 i)⟩⟩
  | succ n ih =>
    intro H hcomm
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_joint_quat_eigenvector H hcomm
    have hv_lp : ‖WithLp.toLp 2 v‖ = 1 := by
      have h := TauCeti.star_dotProduct_self_ofLp (WithLp.toLp 2 v)
      rw [WithLp.ofLp_toLp, hv_norm] at h
      have hsq : ‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 v‖ = 1 := by
        have hre := congrArg QuaternionAlgebra.re h.symm
        simpa only [sq, ← Quaternion.coe_mul, Quaternion.re_coe, QuaternionAlgebra.re_one] using hre
      nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    obtain ⟨A, hA⟩ := TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq
      (Fin.last n) hv_lp
    have hAv : A.val *ᵥ Pi.single (Fin.last n) 1 = v := by
      have h := congrArg WithLp.ofLp hA
      simpa [TauCeti.quaternionUnitaryIsometry_apply] using h
    -- Conjugating `H` by `A⁻¹` puts `v` at `e_{last}`, so every `A⁻¹ h A` is block-diagonal
    -- with its `(last, last)` entry in `S¹ ⊂ ℂ ↪ ℍ`.
    have hblock : ∀ h ∈ H, ∃ (B : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) (z : Circle),
        (A⁻¹ * h * A).val =
          Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (B.val i) 0)
            (Fin.snoc 0 (Quaternion.ofComplex (z : ℂ)))) := by
      intro h hh
      obtain ⟨z, hz⟩ := hv_eig h hh
      let M : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) := A⁻¹ * h * A
      have hMlast : M.val *ᵥ Pi.single (Fin.last n) 1 =
          Pi.single (Fin.last n) (Quaternion.ofComplex (z : ℂ)) := by
        have h1 : M.val *ᵥ Pi.single (Fin.last n) 1 = (A⁻¹).val *ᵥ (h.val *ᵥ v) := by
          simp only [M, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hAv]
        rw [h1]
        have hvz : h.val *ᵥ v = MulOpposite.op (Quaternion.ofComplex (z : ℂ)) • v := by
          funext i
          exact congrFun hz i
        rw [hvz, Matrix.mulVec_smul, ← hAv, Matrix.mulVec_mulVec]
        have hAA : (A⁻¹).val * A.val = 1 := A.property.1
        rw [hAA, Matrix.one_mulVec]
        funext i
        by_cases hi : i = Fin.last n
        · subst hi; simp
        · simp [Pi.single_eq_of_ne hi]
      have hcol : ∀ i : Fin n, M.val i.castSucc (Fin.last n) = 0 := fun i ↦ by
        have hi := congrFun hMlast i.castSucc
        simpa only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          (Fin.castSucc_lt_last i).ne, ite_false] using hi
      have hcorner : M.val (Fin.last n) (Fin.last n) = Quaternion.ofComplex (z : ℂ) := by
        have hi := congrFun hMlast (Fin.last n)
        simpa only [mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hi
      have hrow : ∀ j : Fin n, M.val (Fin.last n) j.castSucc = 0 := by
        intro j
        have hunit := congrFun (congrFun M.property.1 (Fin.last n)) j.castSucc
        simp only [Matrix.mul_apply, star_apply, Fin.sum_univ_castSucc, hcol, star_zero, zero_mul,
          Finset.sum_const_zero, zero_add, hcorner,
          Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne'] at hunit
        have hzu := quaternion_ofComplex_mem_unitary z
        calc M.val (Fin.last n) j.castSucc
            = Quaternion.ofComplex (z : ℂ) * star (Quaternion.ofComplex (z : ℂ)) *
                M.val (Fin.last n) j.castSucc := by rw [hzu.2, one_mul]
          _ = 0 := by rw [mul_assoc, hunit, mul_zero]
      let Bmat : Matrix (Fin n) (Fin n) ℍ[ℝ] := fun i j ↦ M.val i.castSucc j.castSucc
      have hM_eq : M.val = Matrix.of (Fin.snoc (fun i ↦ Fin.snoc (Bmat i) 0)
          (Fin.snoc 0 (Quaternion.ofComplex (z : ℂ)))) := by
        apply Matrix.ext
        intro i j
        induction i using Fin.lastCases with
        | last =>
          induction j using Fin.lastCases with
          | last => simpa using hcorner
          | cast j => simpa using hrow j
        | cast i =>
          induction j using Fin.lastCases with
          | last => simpa using hcol i
          | cast j => simp [Bmat]
      have hB_unit : Bmat ∈ unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]) := by
        rw [Unitary.mem_iff]
        constructor
        · apply Matrix.ext
          intro i j
          have h1 := congrFun (congrFun M.property.1 i.castSucc) j.castSucc
          simpa only [Matrix.mul_apply, star_apply, Fin.sum_univ_castSucc, hrow, star_zero,
            zero_mul, add_zero, Matrix.one_apply, Fin.castSucc_inj] using h1
        · apply Matrix.ext
          intro i j
          have h2 := congrFun (congrFun M.property.2 i.castSucc) j.castSucc
          simpa only [Matrix.mul_apply, star_apply, Fin.sum_univ_castSucc, hcol, star_zero,
            mul_zero, add_zero, Matrix.one_apply, Fin.castSucc_inj] using h2
      exact ⟨⟨Bmat, hB_unit⟩, z, hM_eq⟩
    -- Project the upper-left `n × n` blocks into a commutative subgroup of `Sp(n)`.
    let projSet : Set (unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :=
      {B | ∃ h ∈ H, ∀ i j : Fin n, B.val i j = (A⁻¹ * h * A).val i.castSucc j.castSucc}
    have hproj_mul : ∀ B₁ B₂ : unitary (Matrix (Fin n) (Fin n) ℍ[ℝ]),
        B₁ ∈ projSet → B₂ ∈ projSet → B₁ * B₂ ∈ projSet := by
      rintro B₁ B₂ ⟨h₁, hh₁, hB₁⟩ ⟨h₂, hh₂, hB₂⟩
      obtain ⟨_, _, hM₁⟩ := hblock h₁ hh₁
      obtain ⟨_, _, hM₂⟩ := hblock h₂ hh₂
      refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, fun i j ↦ ?_⟩
      have hconj_mul : A⁻¹ * (h₁ * h₂) * A = (A⁻¹ * h₁ * A) * (A⁻¹ * h₂ * A) := by group
      rw [hconj_mul]
      change ∑ k : Fin n, B₁.val i k * B₂.val k j =
        ∑ k : Fin (n + 1), (A⁻¹ * h₁ * A).val i.castSucc k * (A⁻¹ * h₂ * A).val k j.castSucc
      rw [Fin.sum_univ_castSucc]
      have hlast0 : (A⁻¹ * h₁ * A).val i.castSucc (Fin.last n) = 0 := by simp [hM₁]
      simp only [hlast0, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hB₁ i k, hB₂ k j]
    let K : Subgroup (unitary (Matrix (Fin n) (Fin n) ℍ[ℝ])) :=
      { carrier := projSet
        one_mem' := ⟨1, H.one_mem, fun i j ↦ by simp [Matrix.one_apply, Fin.castSucc_inj]⟩
        mul_mem' := fun {a b} ha hb ↦ hproj_mul a b ha hb
        inv_mem' := by
          rintro B ⟨h, hh, hB⟩
          refine ⟨h⁻¹, H.inv_mem hh, fun i j ↦ ?_⟩
          have hconj_inv : A⁻¹ * h⁻¹ * A = (A⁻¹ * h * A)⁻¹ := by group
          rw [hconj_inv, ← Unitary.star_eq_inv, ← Unitary.star_eq_inv, Unitary.coe_star,
            Unitary.coe_star]
          simp [star_apply, hB j i] }
    have hcommK : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a := by
      rintro B₁ ⟨h₁, hh₁, hB₁⟩ B₂ ⟨h₂, hh₂, hB₂⟩
      obtain ⟨_, _, hM₁⟩ := hblock h₁ hh₁
      obtain ⟨_, _, hM₂⟩ := hblock h₂ hh₂
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      have h12 : (A⁻¹ * h₁ * A) * (A⁻¹ * h₂ * A) = (A⁻¹ * h₂ * A) * (A⁻¹ * h₁ * A) := by
        have h := congrArg (fun x ↦ A⁻¹ * x * A) (hcomm h₁ hh₁ h₂ hh₂)
        calc (A⁻¹ * h₁ * A) * (A⁻¹ * h₂ * A) = A⁻¹ * (h₁ * h₂) * A := by group
          _ = A⁻¹ * (h₂ * h₁) * A := h
          _ = (A⁻¹ * h₂ * A) * (A⁻¹ * h₁ * A) := by group
      have h12ij :
          ((A⁻¹ * h₁ * A).val * (A⁻¹ * h₂ * A).val) i.castSucc j.castSucc =
          ((A⁻¹ * h₂ * A).val * (A⁻¹ * h₁ * A).val) i.castSucc j.castSucc :=
        congrFun (congrFun (congrArg Subtype.val h12) i.castSucc) j.castSucc
      simp only [Matrix.mul_apply, Fin.sum_univ_castSucc] at h12ij
      have hl1 : (A⁻¹ * h₁ * A).val i.castSucc (Fin.last n) = 0 := by simp [hM₁]
      have hl2 : (A⁻¹ * h₂ * A).val i.castSucc (Fin.last n) = 0 := by simp [hM₂]
      rw [hl1, hl2, zero_mul, zero_mul, add_zero, add_zero] at h12ij
      change ∑ k : Fin n, B₁.val i k * B₂.val k j = ∑ k : Fin n, B₂.val i k * B₁.val k j
      exact (Finset.sum_congr rfl fun k _ ↦ by rw [hB₁ i k, hB₂ k j]).trans <|
        h12ij.trans (Finset.sum_congr rfl fun k _ ↦ by rw [hB₂ i k, hB₁ k j])
    obtain ⟨g0, hg0⟩ := ih K hcommK
    let g : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ]) :=
      compactSymplecticSuccEmb n g0 * A⁻¹
    refine ⟨g, fun h hh ↦ ?_⟩
    obtain ⟨B, z, hM⟩ := hblock h hh
    have hBK : B ∈ K := ⟨h, hh, fun i j ↦ by simp [hM]⟩
    obtain ⟨w, hw⟩ := mem_compactSymplecticMaximalTorus_iff.mp (hg0 B hBK)
    rw [mem_compactSymplecticMaximalTorus_iff]
    let wz : Fin (n + 1) → Circle := Fin.snoc w z
    refine ⟨wz, Subtype.ext ?_⟩
    have hconj : g * h * g⁻¹ =
        compactSymplecticSuccEmb n g0 * (A⁻¹ * h * A) * (compactSymplecticSuccEmb n g0)⁻¹ := by
      simp only [g]; group
    rw [hconj]
    have hinv_g0 : ((compactSymplecticSuccEmb n g0)⁻¹).val = blockSucc (g0⁻¹).val := by
      rw [← map_inv]; rfl
    change (compactSymplecticTorusHom (n + 1) wz).val =
      (compactSymplecticSuccEmb n g0).val * (A⁻¹ * h * A).val *
        ((compactSymplecticSuccEmb n g0)⁻¹).val
    rw [coe_compactSymplecticTorusHom, compactSymplecticSuccEmb_def, hinv_g0]
    let Mmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ[ℝ] := (A⁻¹ * h * A).val
    have hM_cc : ∀ i j : Fin n, Mmat i.castSucc j.castSucc = B.val i j :=
      fun i j ↦ by simp [Mmat, hM]
    have hM_cl : ∀ i : Fin n, Mmat i.castSucc (Fin.last n) = 0 :=
      fun i ↦ by simp [Mmat, hM]
    have hM_lc : ∀ j : Fin n, Mmat (Fin.last n) j.castSucc = 0 :=
      fun j ↦ by simp [Mmat, hM]
    have hM_ll : Mmat (Fin.last n) (Fin.last n) = Quaternion.ofComplex (z : ℂ) := by
      simp [Mmat, hM]
    have hg0B : g0.val * B.val * (g0⁻¹).val = (compactSymplecticTorusHom n w).val :=
      (congrArg Subtype.val hw).symm
    change diagonal (fun k : Fin (n + 1) ↦ Quaternion.ofComplex (wz k : ℂ)) =
      blockSucc g0.val * Mmat * blockSucc (g0⁻¹).val
    apply Matrix.ext
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [diagonal_apply_eq, wz, Fin.snoc_last, Matrix.mul_apply, Fin.sum_univ_castSucc,
          blockSucc_last_castSucc, blockSucc_last_last, blockSucc_castSucc_last,
          hM_lc, hM_ll, zero_mul, mul_zero, Finset.sum_const_zero, zero_add,
          one_mul, mul_one]
      | cast j =>
        simp only [diagonal_apply_ne _ (Fin.castSucc_lt_last j).ne', Matrix.mul_apply,
          Fin.sum_univ_castSucc, blockSucc_last_castSucc, blockSucc_last_last,
          blockSucc_castSucc_castSucc, hM_lc, hM_ll, zero_mul, mul_zero,
          Finset.sum_const_zero, zero_add, add_zero, one_mul]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [diagonal_apply_ne _ (Fin.castSucc_lt_last i).ne, Matrix.mul_apply,
          Fin.sum_univ_castSucc, blockSucc_castSucc_castSucc, blockSucc_castSucc_last,
          blockSucc_last_last, hM_cc, hM_cl, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
      | cast j =>
        have hLHS : (diagonal (fun k : Fin (n + 1) ↦ Quaternion.ofComplex (wz k : ℂ)))
            i.castSucc j.castSucc = (compactSymplecticTorusHom n w).val i j := by
          simp [wz, diagonal_apply, Fin.castSucc_inj]
        rw [hLHS, ← hg0B]
        simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, blockSucc_castSucc_castSucc,
          blockSucc_castSucc_last, blockSucc_last_castSucc, hM_cc, hM_cl,
          zero_mul, mul_zero, add_zero]

end CompactSymplecticGeneral

/-! ### Sharp negative witness: failure of simultaneous conjugacy in `SO(3)` -/

section CounterexampleSO3

/-- Diagonal reflection matrix $\mathrm{diag}(a, b, c) \in \mathrm{SO}(3)$ when
$a, b, c \in \{\pm 1\}$ and $a b c = 1$. -/
private def diagSO3 (a b c : ℝ) (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hdet : a * b * c = 1) : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨diagonal ![a, b, c], by
    refine mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc]
    · simp [det_diagonal, Fin.prod_univ_three, hdet]⟩

/-- The canonical block-$\mathrm{SO}(2)$ maximal torus inside $\mathrm{SO}(3)$ consisting of
rotations fixing the third basis vector $e_2$. -/
def specialOrthogonalThreeTorus : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) where
  carrier := {g | (g : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    have hg2 : (g : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := hg
    have hh2 : (h : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := hh
    have hrow_g : ∀ j : Fin 3, j ≠ 2 → (g : Matrix (Fin 3) (Fin 3) ℝ) 2 j = 0 := by
      have hmul : g.val * g.valᵀ = 1 := by
        simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using g.property.1.2
      have hnorm := congrFun (congrFun hmul 2) 2
      simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three,
        Matrix.one_apply_eq, hg2] at hnorm
      intro j hj
      fin_cases j
      · change g.val 2 0 = 0; nlinarith [sq_nonneg (g.val 2 0), sq_nonneg (g.val 2 1)]
      · change g.val 2 1 = 0; nlinarith [sq_nonneg (g.val 2 0), sq_nonneg (g.val 2 1)]
      · exact (hj rfl).elim
    change ((g : Matrix (Fin 3) (Fin 3) ℝ) * (h : Matrix (Fin 3) (Fin 3) ℝ)) 2 2 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_three,
      hrow_g 0 (by decide), hrow_g 1 (by decide), zero_mul, zero_add]
    rw [hg2, hh2, mul_one]
  inv_mem' {g} hg := by
    change (star (g : Matrix (Fin 3) (Fin 3) ℝ)) 2 2 = 1
    simpa [star_eq_conjTranspose] using hg

/-- Membership in `Matrix.specialOrthogonalThreeTorus` is characterized by fixing $e_2$. -/
@[simp, grind =]
theorem mem_specialOrthogonalThreeTorus_iff (g : specialOrthogonalGroup (Fin 3) ℝ) :
    g ∈ specialOrthogonalThreeTorus ↔ (g : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 :=
  Iff.rfl

/-- **Sharp counterexample in $\mathrm{SO}(3)$**: the Klein four-subgroup
$V_4 = \{\mathrm{diag}(\pm 1, \pm 1, \pm 1) \mid \det = 1\} \le \mathrm{SO}(3)$ is commutative,
yet no element of $\mathrm{SO}(3)$ conjugates $V_4$ into the maximal torus
$\mathrm{SO}(2) \times \{1\} \le \mathrm{SO}(3)$. -/
theorem not_isSimultaneouslyConjugateToTorus_specialOrthogonalThree :
    ¬ Group.IsSimultaneouslyConjugateToTorus specialOrthogonalThreeTorus := by
  intro hsim
  let d1 : specialOrthogonalGroup (Fin 3) ℝ :=
    diagSO3 1 (-1) (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let d2 : specialOrthogonalGroup (Fin 3) ℝ :=
    diagSO3 (-1) 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let d3 : specialOrthogonalGroup (Fin 3) ℝ :=
    diagSO3 (-1) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let V4 : Subgroup (specialOrthogonalGroup (Fin 3) ℝ) :=
    Subgroup.closure ({d1, d2, d3} : Set (specialOrthogonalGroup (Fin 3) ℝ))
  have hdiag_mem : ∀ x ∈ V4, (x : Matrix (Fin 3) (Fin 3) ℝ).IsDiag := by
    intro x hx
    refine Subgroup.closure_induction
      (p := fun (y : specialOrthogonalGroup (Fin 3) ℝ) _ ↦ (y : Matrix (Fin 3) (Fin 3) ℝ).IsDiag)
      ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl | rfl) <;> exact isDiag_diagonal _
    · exact isDiag_one
    · intro a b _ _ ha hb
      rw [Submonoid.coe_mul, ← ha.diagonal_diag, ← hb.diagonal_diag, diagonal_mul_diagonal]
      exact isDiag_diagonal _
    · intro a _ ha
      change (star (a : Matrix (Fin 3) (Fin 3) ℝ)).IsDiag
      rw [star_eq_conjTranspose]
      exact ha.conjTranspose
  have hcomm : ∀ a ∈ V4, ∀ b ∈ V4, a * b = b * a := by
    intro a ha b hb
    apply Subtype.ext
    rw [Submonoid.coe_mul, Submonoid.coe_mul, ← (hdiag_mem a ha).diagonal_diag,
      ← (hdiag_mem b hb).diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; exact mul_comm _ _
  obtain ⟨g, hg⟩ := hsim V4 hcomm
  have h1 : ((g * d1 * g⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 2 2 =
      1 := (mem_specialOrthogonalThreeTorus_iff _).mp (hg d1 (Subgroup.subset_closure (by simp)))
  have h2 : ((g * d2 * g⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 2 2 =
      1 := (mem_specialOrthogonalThreeTorus_iff _).mp (hg d2 (Subgroup.subset_closure (by simp)))
  have h3 : ((g * d3 * g⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) 2 2 =
      1 := (mem_specialOrthogonalThreeTorus_iff _).mp (hg d3 (Subgroup.subset_closure (by simp)))
  have heval : ∀ (a b c : ℝ) (ha hb hc hdet),
      ((g * diagSO3 a b c ha hb hc hdet * g⁻¹ : specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) 2 2 =
        a * (g.val 2 0) ^ 2 + b * (g.val 2 1) ^ 2 + c * (g.val 2 2) ^ 2 := by
    intro a b c ha hb hc hdet
    change ((g.val * diagonal ![a, b, c]) * star g.val) 2 2 = _
    simp only [Matrix.mul_apply, diagonal_apply, star_apply, star_trivial, Fin.sum_univ_three,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [heval] at h1 h2 h3
  have hnorm : (g.val 2 0) ^ 2 + (g.val 2 1) ^ 2 + (g.val 2 2) ^ 2 = 1 := by
    have hmul : g.val * g.valᵀ = 1 := by
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using g.property.1.2
    have hrow := congrFun (congrFun hmul 2) 2
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at hrow
    linarith [sq (g.val 2 0), sq (g.val 2 1), sq (g.val 2 2)]
  linarith

end CounterexampleSO3

end SimultaneousConjugacyClassical

end Matrix
