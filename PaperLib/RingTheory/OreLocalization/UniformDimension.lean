module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Algebra.Module.Submodule.Essential

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Goldie Uniform Dimension, Uniform Modules, and Finite Goldie Dimension

This module develops the lattice-theoretic and module-theoretic foundations of Goldie uniform
dimension, uniform modules, and finite Goldie dimension over semirings and rings, building directly
on `TauCeti.IsEssential`:

1. **Supremum-independent families of nonzero submodules**:
   - `Module.HasIndependentSubmodulesOfCard`: existence of an indexed family of $n$ nonzero
     submodules that are supremum-independent (`iSupIndep`).
   - Low-cardinality characterizations at $n = 0$, $n = 1$ (`Nontrivial M`), and $n = 2$ (existence
     of two disjoint nonzero submodules), downward closure in $n$, and invariance/transfer along
     order isomorphisms, injective linear maps, submodules, linear equivalences, and ring
     equivalences.
2. **Goldie uniform dimension (`Module.uniformDim`) and left uniform dimension
   (`Ring.leftUniformDim`)**:
   - Exact supremum definition in $\mathbb{N}_\infty$ (`Module.uniformDim`,
     `Ring.leftUniformDim`), order bounds (`Module.uniformDim_le_iff`,
     `Module.le_uniformDim_of_hasIndependentSubmodulesOfCard`), monotonicity along injective linear
     maps and submodules (`Module.uniformDim_le_of_injective`, `Submodule.uniformDim_le`),
     invariance (`LinearEquiv.uniformDim_eq`, `RingEquiv.leftUniformDim_eq`), and characterization
     of uniform dimension $0$ (`Subsingleton M`) and $\ge 1$ (`Nontrivial M`).
3. **Uniform modules (`Module.IsUniform`)**:
   - Class mixin `Module.IsUniform` characterized via `TauCeti.IsEssential` on all nonzero
     submodules, pairwise non-disjointness, nonvanishing binary intersections, and
     $\mathrm{udim}_R(M) = 1$ (`Module.isUniform_tfae`), together with inheritance of uniform
     dimension $1$ by nonzero submodules (`Module.IsUniform.uniformDim_submodule_eq_one`).
4. **Finite Goldie dimension (`Module.HasFiniteGoldieDim`)**:
   - Absence of infinite $\mathbb{N}$-indexed supremum-independent sequences of nonzero submodules,
     prefix-disjointness equivalence (`iSupIndep_nat_iff`,
     `Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot`), inheritance along injective
     linear maps and submodules, and sufficiency of finite uniform dimension or Noetherianity.
5. **Non-vacuity and non-tautology witnesses**:
   - Concrete witnesses on $\mathbb{Z}$ (`Module.IsUniform ℤ ℤ`, `Ring.leftUniformDim ℤ = 1`),
     $\mathbb{Z} \times \mathbb{Z}$ (`¬ Module.IsUniform ℤ (ℤ × ℤ)`), and
     $\mathbb{N} \to_0 \mathbb{Q}$ (`¬ Module.HasFiniteGoldieDim ℚ (ℕ →₀ ℚ)`).

## Main declarations

* `Module.HasIndependentSubmodulesOfCard`, `OrderIso.exists_ne_bot_and_iSupIndep_iff`,
  `Module.HasIndependentSubmodulesOfCard.of_injective`,
  `Submodule.hasIndependentSubmodulesOfCard`, `LinearEquiv.hasIndependentSubmodulesOfCard_iff`,
  `RingEquiv.hasIndependentSubmodulesOfCard_iff`
* `Module.uniformDim`, `Ring.leftUniformDim`, `Module.uniformDim_le_of_injective`,
  `Submodule.uniformDim_le`, `LinearEquiv.uniformDim_eq`, `RingEquiv.leftUniformDim_eq`,
  `Module.uniformDim_eq_zero_iff`, `Module.one_le_uniformDim_iff_nontrivial`
* `Module.IsUniform`, `Module.isUniform_iff`, `Module.isUniform_iff_not_disjoint`,
  `Module.isUniform_iff_inf_ne_bot`, `Module.uniformDim_eq_one_iff`, `Module.isUniform_tfae`,
  `Module.IsUniform.uniformDim_submodule_eq_one`
* `Module.HasFiniteGoldieDim`, `iSupIndep_nat_iff`,
  `Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot`,
  `Module.HasFiniteGoldieDim.of_injective`, `Submodule.hasFiniteGoldieDim`,
  `LinearEquiv.hasFiniteGoldieDim_iff`, `Module.hasFiniteGoldieDim_of_uniformDim_lt_top`,
  `Module.hasFiniteGoldieDim_of_isNoetherian`
-/

@[expose] public section

section OrderIso

/-- Any order isomorphism between complete lattices preserves and reflects the existence of a
supremum-independent family of $n$ non-bottom elements. -/
theorem OrderIso.exists_ne_bot_and_iSupIndep_iff {α β : Type*} [CompleteLattice α]
    [CompleteLattice β] (o : α ≃o β) (n : ℕ) :
    (∃ U : Fin n → α, (∀ i, U i ≠ ⊥) ∧ iSupIndep U) ↔
      (∃ U : Fin n → β, (∀ i, U i ≠ ⊥) ∧ iSupIndep U) :=
  ⟨fun ⟨U, hne, hind⟩ ↦
      ⟨o ∘ U, fun i ↦ by rw [Function.comp_apply, ← o.map_bot]; exact o.injective.ne (hne i),
        hind.map_orderIso o⟩,
    fun ⟨U, hne, hind⟩ ↦
      ⟨o.symm ∘ U,
        fun i ↦ by rw [Function.comp_apply, ← o.symm.map_bot]; exact o.symm.injective.ne (hne i),
        hind.map_orderIso o.symm⟩⟩

/-- In any compactly generated modular complete lattice, supremum independence of a sequence
$f : \mathbb{N} \to \alpha$ is equivalent to prefix disjointness
$\forall n,\, f(n) \sqcap \bigsqcup_{k < n} f(k) = \bot$. -/
theorem iSupIndep_nat_iff {α : Type*} [CompleteLattice α] [IsModularLattice α]
    [IsCompactlyGenerated α] {f : ℕ → α} :
    iSupIndep f ↔ ∀ n, f n ⊓ (⨆ k < n, f k) = ⊥ := by
  refine ⟨fun hf n ↦ disjoint_iff.mp ?_, fun h ↦ iSupIndep_iff_supIndep.mpr fun s ↦ ?_⟩
  · exact hf.disjoint_biSup (y := {k | k < n}) (by simp)
  · have hrange : ∀ m : ℕ, (Finset.range m).SupIndep f := by
      intro m
      induction m with
      | zero => exact Finset.supIndep_empty f
      | succ m ih =>
        rw [Finset.range_add_one]
        refine ih.insert (disjoint_iff.mpr ?_)
        rw [Finset.sup_eq_iSup]
        simpa [Finset.mem_range] using h m
    refine (hrange (s.sup id + 1)).subset fun k hk ↦ Finset.mem_range.mpr ?_
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)

end OrderIso

section IndependentSubmodulesAndUniformDimension

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

variable (R M) in
/-- A left $R$-module $M$ admits an independent family of $n$ nonzero submodules if there exist $n$
nonzero submodules $U_0, \dots, U_{n-1} \le M$ whose indexed family is supremum-independent
(`iSupIndep`). -/
def Module.HasIndependentSubmodulesOfCard (n : ℕ) : Prop :=
  ∃ U : Fin n → Submodule R M, (∀ i, U i ≠ ⊥) ∧ iSupIndep U

variable (R M) in
/-- Definitional equation for `Module.HasIndependentSubmodulesOfCard`. -/
theorem Module.hasIndependentSubmodulesOfCard_def (n : ℕ) :
    Module.HasIndependentSubmodulesOfCard R M n =
      (∃ U : Fin n → Submodule R M, (∀ i, U i ≠ ⊥) ∧ iSupIndep U) :=
  rfl

/-- Characterization of `Module.HasIndependentSubmodulesOfCard` via `Fin n`-indexed families. -/
@[grind =]
theorem Module.hasIndependentSubmodulesOfCard_iff {n : ℕ} :
    Module.HasIndependentSubmodulesOfCard R M n ↔
      ∃ U : Fin n → Submodule R M, (∀ i, U i ≠ ⊥) ∧ iSupIndep U :=
  Iff.rfl

variable (R M) in
/-- Every $R$-module vacuously admits an independent family of $0$ nonzero submodules. -/
theorem Module.HasIndependentSubmodulesOfCard.zero : Module.HasIndependentSubmodulesOfCard R M 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Existence of an independent family of $n$ nonzero submodules is downward closed in $n$. -/
theorem Module.HasIndependentSubmodulesOfCard.anti {m n : ℕ} (hmn : m ≤ n)
    (h : Module.HasIndependentSubmodulesOfCard R M n) :
    Module.HasIndependentSubmodulesOfCard R M m := by
  rcases h with ⟨U, hne, hind⟩
  refine ⟨fun i ↦ U (Fin.castLE hmn i), fun i ↦ hne (Fin.castLE hmn i), ?_⟩
  exact hind.comp (Fin.castLE_injective hmn)

/-- A left $R$-module $M$ admits a family of $1$ nonzero independent submodule if and only if $M$
is nontrivial. -/
theorem Module.hasIndependentSubmodulesOfCard_one_iff :
    Module.HasIndependentSubmodulesOfCard R M 1 ↔ Nontrivial M := by
  rw [Module.hasIndependentSubmodulesOfCard_iff]
  constructor
  · rintro ⟨U, hne, -⟩
    obtain ⟨x, -, hx0⟩ := (Submodule.ne_bot_iff (U 0)).mp (hne 0)
    exact ⟨⟨x, 0, hx0⟩⟩
  · intro hnt
    refine ⟨fun _ ↦ ⊤, fun _ ↦ top_ne_bot, ?_⟩
    rw [iSupIndep_def]
    intro i
    have hempty : (⨆ (j : Fin 1) (_ : j ≠ i), (⊤ : Submodule R M)) = ⊥ := by
      simp [Subsingleton.elim _ i]
    rw [hempty]
    exact disjoint_bot_right

/-- A left $R$-module $M$ admits an independent family of $2$ nonzero submodules if and only if $M$
contains two disjoint nonzero submodules. -/
theorem Module.hasIndependentSubmodulesOfCard_two_iff :
    Module.HasIndependentSubmodulesOfCard R M 2 ↔
      ∃ I J : Submodule R M, I ≠ ⊥ ∧ J ≠ ⊥ ∧ Disjoint I J := by
  rw [Module.hasIndependentSubmodulesOfCard_iff]
  constructor
  · rintro ⟨U, hne, hind⟩
    refine ⟨U 0, U 1, hne 0, hne 1, ?_⟩
    have h0 := hind 0
    have hle : U 1 ≤ ⨆ (j : Fin 2) (_ : j ≠ 0), U j :=
      le_iSup₂ (f := fun (j : Fin 2) (_ : j ≠ 0) ↦ U j) 1 (by decide)
    exact h0.mono_right hle
  · rintro ⟨I, J, hI, hJ, hdisj⟩
    let U : Fin 2 → Submodule R M := ![I, J]
    refine ⟨U, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hI
      · exact hJ
    · rw [iSupIndep_def]
      intro i
      fin_cases i
      · change Disjoint I (⨆ (j : Fin 2) (_ : j ≠ 0), U j)
        have hsup : (⨆ (j : Fin 2) (_ : j ≠ 0), U j) = J := by
          refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
            (le_iSup₂ (f := fun (j : Fin 2) (_ : j ≠ 0) ↦ U j) 1 (by decide))
          fin_cases j
          · exact (hj rfl).elim
          · exact le_rfl
        rw [hsup]
        exact hdisj
      · change Disjoint J (⨆ (j : Fin 2) (_ : j ≠ 1), U j)
        have hsup : (⨆ (j : Fin 2) (_ : j ≠ 1), U j) = I := by
          refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
            (le_iSup₂ (f := fun (j : Fin 2) (_ : j ≠ 1) ↦ U j) 0 (by decide))
          fin_cases j
          · exact le_rfl
          · exact (hj rfl).elim
        rw [hsup]
        exact hdisj.symm

/-- An injective $R$-linear map $f : N \to_R M$ transports independent families of $n$ nonzero
submodules from $N$ to $M$. -/
theorem Module.HasIndependentSubmodulesOfCard.of_injective {f : N →ₗ[R] M}
    (hf : Function.Injective f) {n : ℕ} (h : Module.HasIndependentSubmodulesOfCard R N n) :
    Module.HasIndependentSubmodulesOfCard R M n := by
  rcases h with ⟨U, hne, hind⟩
  refine ⟨fun i ↦ (U i).map f, fun i hc ↦ hne i ?_, LinearMap.iSupIndep_map f hf hind⟩
  rw [eq_bot_iff]
  intro x hx
  have hfx : f x ∈ (⊥ : Submodule R M) := hc ▸ Submodule.mem_map_of_mem hx
  exact (Submodule.mem_bot R).mpr (hf (by rw [(Submodule.mem_bot R).mp hfx, map_zero]))

/-- If a submodule $K \le M$ admits an independent family of $n$ nonzero submodules, then so does
the ambient module $M$. -/
theorem Submodule.hasIndependentSubmodulesOfCard (K : Submodule R M) {n : ℕ}
    (h : Module.HasIndependentSubmodulesOfCard R K n) :
    Module.HasIndependentSubmodulesOfCard R M n :=
  h.of_injective K.injective_subtype

/-- An $R$-linear equivalence $M \simeq_R N$ preserves and reflects
`Module.HasIndependentSubmodulesOfCard`. -/
theorem LinearEquiv.hasIndependentSubmodulesOfCard_iff (e : M ≃ₗ[R] N) (n : ℕ) :
    Module.HasIndependentSubmodulesOfCard R M n ↔
      Module.HasIndependentSubmodulesOfCard R N n :=
  (Submodule.orderIsoMapComap e).exists_ne_bot_and_iSupIndep_iff n

/-- A ring equivalence $R \simeq S$ preserves and reflects
`Module.HasIndependentSubmodulesOfCard` on the left regular module. -/
theorem RingEquiv.hasIndependentSubmodulesOfCard_iff {S : Type*} [Semiring S]
    (e : R ≃+* S) (n : ℕ) :
    Module.HasIndependentSubmodulesOfCard R R n ↔
      Module.HasIndependentSubmodulesOfCard S S n := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let l : R →ₛₗ[e.toRingHom] S :=
    { toAddHom := e.toAddEquiv.toAddHom
      map_smul' := e.map_mul }
  exact (Submodule.orderIsoMapComapOfBijective l e.bijective).exists_ne_bot_and_iSupIndep_iff n

variable (R M) in
/-- The **Goldie uniform dimension** $\mathrm{udim}_R(M) \in \mathbb{N}_\infty$ of a left
$R$-module $M$, defined as the supremum in the complete lattice $\mathbb{N}_\infty$ of all natural
numbers $n$ for which $M$ admits a supremum-independent family of $n$ nonzero submodules. -/
noncomputable def Module.uniformDim : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | Module.HasIndependentSubmodulesOfCard R M n})

variable (R M) in
/-- Definitional equation for `Module.uniformDim`. -/
theorem Module.uniformDim_def :
    Module.uniformDim R M =
      sSup ((Nat.cast : ℕ → ℕ∞) '' {n : ℕ | Module.HasIndependentSubmodulesOfCard R M n}) :=
  rfl

/-- Upper-bound characterization for `Module.uniformDim`: $\mathrm{udim}_R(M) \le k$ if and only if
every $n \in \mathbb{N}$ realized by an independent family of nonzero submodules satisfies
$(n : \mathbb{N}_\infty) \le k$. -/
theorem Module.uniformDim_le_iff (k : ℕ∞) :
    Module.uniformDim R M ≤ k ↔
      ∀ n : ℕ, Module.HasIndependentSubmodulesOfCard R M n → (n : ℕ∞) ≤ k := by
  rw [Module.uniformDim_def, sSup_le_iff]
  constructor
  · intro h n hn
    exact h (n : ℕ∞) ⟨n, hn, rfl⟩
  · rintro h _ ⟨n, hn, rfl⟩
    exact h n hn

/-- Any independent family of $n$ nonzero submodules of $M$ bounds `Module.uniformDim` below by
$n$. -/
theorem Module.le_uniformDim_of_hasIndependentSubmodulesOfCard {n : ℕ}
    (h : Module.HasIndependentSubmodulesOfCard R M n) :
    (n : ℕ∞) ≤ Module.uniformDim R M :=
  le_sSup ⟨n, h, rfl⟩

variable (R) in
/-- The **left Goldie uniform dimension** $\mathrm{ludim}(R) = \mathrm{udim}_R(R) \in
\mathbb{N}_\infty$ of a semiring $R$, defined as the uniform dimension of its left regular
module. -/
noncomputable def Ring.leftUniformDim : ℕ∞ :=
  Module.uniformDim R R

variable (R) in
/-- Definitional equation for `Ring.leftUniformDim`. -/
theorem Ring.leftUniformDim_def :
    Ring.leftUniformDim R = Module.uniformDim R R :=
  rfl

/-- An injective $R$-linear map $f : N \to_R M$ induces the uniform dimension inequality
$\mathrm{udim}_R(N) \le \mathrm{udim}_R(M)$. -/
theorem Module.uniformDim_le_of_injective {f : N →ₗ[R] M} (hf : Function.Injective f) :
    Module.uniformDim R N ≤ Module.uniformDim R M :=
  (Module.uniformDim_le_iff _).mpr fun _ hn ↦
    Module.le_uniformDim_of_hasIndependentSubmodulesOfCard (hn.of_injective hf)

/-- For any submodule $K \le M$, the uniform dimension of $K$ is at most that of $M$:
$\mathrm{udim}_R(K) \le \mathrm{udim}_R(M)$. -/
theorem Submodule.uniformDim_le (K : Submodule R M) :
    Module.uniformDim R K ≤ Module.uniformDim R M :=
  Module.uniformDim_le_of_injective K.injective_subtype

/-- An $R$-linear equivalence $M \simeq_R N$ preserves the uniform dimension
$\mathrm{udim}_R(M)$. -/
theorem LinearEquiv.uniformDim_eq (e : M ≃ₗ[R] N) :
    Module.uniformDim R M = Module.uniformDim R N :=
  le_antisymm
    ((Module.uniformDim_le_iff _).mpr fun _ hn ↦
      Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
        ((e.hasIndependentSubmodulesOfCard_iff _).mp hn))
    ((Module.uniformDim_le_iff _).mpr fun _ hn ↦
      Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
        ((e.hasIndependentSubmodulesOfCard_iff _).mpr hn))

/-- A ring equivalence $R \simeq S$ preserves the left uniform dimension
$\mathrm{ludim}(R)$. -/
theorem RingEquiv.leftUniformDim_eq {S : Type*} [Semiring S] (e : R ≃+* S) :
    Ring.leftUniformDim R = Ring.leftUniformDim S := by
  rw [Ring.leftUniformDim_def, Ring.leftUniformDim_def]
  exact le_antisymm
    ((Module.uniformDim_le_iff _).mpr fun _ hn ↦
      Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
        ((e.hasIndependentSubmodulesOfCard_iff _).mp hn))
    ((Module.uniformDim_le_iff _).mpr fun _ hn ↦
      Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
        ((e.hasIndependentSubmodulesOfCard_iff _).mpr hn))

variable (R M) in
/-- A left $R$-module $M$ has uniform dimension $0$ if and only if $M$ is a subsingleton. -/
theorem Module.uniformDim_eq_zero_iff :
    Module.uniformDim R M = 0 ↔ Subsingleton M := by
  rw [← nonpos_iff_eq_zero, Module.uniformDim_le_iff, ← not_nontrivial_iff_subsingleton,
    ← Module.hasIndependentSubmodulesOfCard_one_iff (R := R) (M := M)]
  constructor
  · intro h h1
    exact absurd (h 1 h1) (by decide)
  · intro hnot1 n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · exact (hnot1 (hn.anti hpos)).elim

variable (R M) in
/-- Any subsingleton $R$-module has uniform dimension $0$. -/
@[simp]
theorem Module.uniformDim_of_subsingleton [Subsingleton M] :
    Module.uniformDim R M = 0 :=
  (Module.uniformDim_eq_zero_iff R M).mpr inferInstance

variable (R M) in
/-- A left $R$-module $M$ satisfies $1 \le \mathrm{udim}_R(M)$ if and only if $M$ is nontrivial. -/
theorem Module.one_le_uniformDim_iff_nontrivial :
    1 ≤ Module.uniformDim R M ↔ Nontrivial M := by
  rw [← Module.hasIndependentSubmodulesOfCard_one_iff (R := R) (M := M)]
  refine ⟨fun h ↦ ?_, fun h1 ↦ by
    simpa using Module.le_uniformDim_of_hasIndependentSubmodulesOfCard h1⟩
  by_contra hnot1
  have h0 : Module.uniformDim R M = 0 := by
    rw [Module.uniformDim_eq_zero_iff, ← not_nontrivial_iff_subsingleton,
      ← Module.hasIndependentSubmodulesOfCard_one_iff (R := R) (M := M)]
    exact hnot1
  rw [h0] at h
  exact absurd h (by decide)

variable (R M) in
/-- A left $R$-module $M$ is **uniform** (`Module.IsUniform`) if $M$ is nontrivial and every nonzero
submodule of $M$ is essential (`TauCeti.IsEssential`). -/
class Module.IsUniform : Prop where
  /-- A uniform module is nontrivial. -/
  nontrivial : Nontrivial M
  /-- Every nonzero submodule of a uniform module is essential (`TauCeti.IsEssential`). -/
  isEssential_of_ne_bot : ∀ ⦃I : Submodule R M⦄, I ≠ ⊥ → TauCeti.IsEssential I

variable (R M) in
/-- Unfolding characterization of `Module.IsUniform` as a propositional equality. -/
theorem Module.isUniform_def :
    Module.IsUniform R M =
      (Nontrivial M ∧ ∀ ⦃I : Submodule R M⦄, I ≠ ⊥ → TauCeti.IsEssential I) :=
  propext ⟨fun ⟨hnt, hess⟩ ↦ ⟨hnt, hess⟩, fun ⟨hnt, hess⟩ ↦ ⟨hnt, hess⟩⟩

/-- A left $R$-module $M$ is uniform if and only if $M$ is nontrivial and every nonzero submodule
is essential (`TauCeti.IsEssential`). -/
@[grind =]
theorem Module.isUniform_iff :
    Module.IsUniform R M ↔ Nontrivial M ∧ ∀ ⦃I : Submodule R M⦄, I ≠ ⊥ → TauCeti.IsEssential I :=
  ⟨fun ⟨hnt, hess⟩ ↦ ⟨hnt, hess⟩, fun ⟨hnt, hess⟩ ↦ ⟨hnt, hess⟩⟩

/-- A left $R$-module $M$ is uniform (`Module.IsUniform`) if and only if $M$ is nontrivial and
every pair of nonzero submodules of $M$ has nonzero intersection. -/
theorem Module.isUniform_iff_inf_ne_bot :
    Module.IsUniform R M ↔
      Nontrivial M ∧ ∀ ⦃I J : Submodule R M⦄, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
  rw [Module.isUniform_iff]
  refine ⟨fun ⟨hnt, h⟩ ↦ ⟨hnt, fun I J hI hJ hinf ↦ hJ (TauCeti.isEssential_iff.mp (h hI) J hinf)⟩,
    fun ⟨hnt, h⟩ ↦ ⟨hnt, fun I hI ↦ TauCeti.isEssential_iff.mpr fun J hinf ↦ ?_⟩⟩
  by_contra hJ
  exact h hI hJ hinf

/-- A left $R$-module $M$ is uniform (`Module.IsUniform`) if and only if $M$ is nontrivial and
no two nonzero submodules of $M$ are disjoint. -/
theorem Module.isUniform_iff_not_disjoint :
    Module.IsUniform R M ↔
      Nontrivial M ∧ ∀ ⦃I J : Submodule R M⦄, I ≠ ⊥ → J ≠ ⊥ → ¬ Disjoint I J := by
  rw [Module.isUniform_iff_inf_ne_bot]
  simp_rw [disjoint_iff]

variable (R M) in
/-- The uniform dimension $\mathrm{udim}_R(M)$ equals $1$ if and only if $M$ is a uniform
$R$-module (`Module.IsUniform`). -/
theorem Module.uniformDim_eq_one_iff :
    Module.uniformDim R M = 1 ↔ Module.IsUniform R M := by
  rw [Module.isUniform_iff_not_disjoint]
  constructor
  · intro h
    have hnt : Nontrivial M := (Module.one_le_uniformDim_iff_nontrivial R M).mp (by rw [h])
    refine ⟨hnt, fun I J hI hJ hdisj ↦ ?_⟩
    have h2 : Module.HasIndependentSubmodulesOfCard R M 2 :=
      Module.hasIndependentSubmodulesOfCard_two_iff.mpr ⟨I, J, hI, hJ, hdisj⟩
    have hle := Module.le_uniformDim_of_hasIndependentSubmodulesOfCard h2
    rw [h] at hle
    exact absurd hle (by decide)
  · rintro ⟨hnt, hunif⟩
    apply le_antisymm
    · rw [Module.uniformDim_le_iff]
      intro n hn
      by_contra! hgt
      have h2le : 2 ≤ n := by
        exact_mod_cast Order.add_one_le_of_lt hgt
      have h2 : Module.HasIndependentSubmodulesOfCard R M 2 := hn.anti h2le
      rcases Module.hasIndependentSubmodulesOfCard_two_iff.mp h2 with ⟨I, J, hI, hJ, hdisj⟩
      exact hunif hI hJ hdisj
    · exact (Module.one_le_uniformDim_iff_nontrivial R M).mpr hnt

variable (R M) in
/-- For a left $R$-module $M$, the following conditions are equivalent:
1. $M$ is a uniform $R$-module (`Module.IsUniform`);
2. $M$ is nontrivial and no two nonzero submodules $I, J \le M$ are disjoint;
3. $M$ is nontrivial and $I \sqcap J \neq \bot$ for all nonzero submodules $I, J \le M$;
4. $\mathrm{udim}_R(M) = 1$. -/
theorem Module.isUniform_tfae :
    List.TFAE
      [Module.IsUniform R M,
       Nontrivial M ∧ ∀ ⦃I J : Submodule R M⦄, I ≠ ⊥ → J ≠ ⊥ → ¬ Disjoint I J,
       Nontrivial M ∧ ∀ ⦃I J : Submodule R M⦄, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥,
       Module.uniformDim R M = 1] := by
  tfae_have 1 ↔ 2 := Module.isUniform_iff_not_disjoint
  tfae_have 1 ↔ 3 := Module.isUniform_iff_inf_ne_bot
  tfae_have 4 ↔ 1 := Module.uniformDim_eq_one_iff R M
  tfae_finish

/-- Every nonzero submodule $K \ne \bot$ of a uniform module $M$ has uniform dimension $1$. -/
theorem Module.IsUniform.uniformDim_submodule_eq_one (hM : Module.IsUniform R M)
    {K : Submodule R M} (hK : K ≠ ⊥) :
    Module.uniformDim R K = 1 := by
  apply le_antisymm
  · exact K.uniformDim_le.trans_eq ((Module.uniformDim_eq_one_iff R M).mpr hM)
  · rw [Module.one_le_uniformDim_iff_nontrivial]
    obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).mp hK
    exact ⟨⟨⟨x, hxK⟩, 0, Subtype.coe_ne_coe.mp hx0⟩⟩

variable (R M) in
/-- A left $R$-module $M$ has **finite Goldie dimension** (`Module.HasFiniteGoldieDim`) if $M$
contains no infinite $\mathbb{N}$-indexed supremum-independent sequence of nonzero submodules. -/
class Module.HasFiniteGoldieDim : Prop where
  /-- Absence of an infinite supremum-independent sequence of nonzero submodules. -/
  not_exists_nat_indep : ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊥) ∧ iSupIndep f

variable (R M) in
/-- Unfolding characterization of `Module.HasFiniteGoldieDim` as a propositional equality. -/
theorem Module.hasFiniteGoldieDim_def :
    Module.HasFiniteGoldieDim R M =
      (¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊥) ∧ iSupIndep f) :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Module.HasFiniteGoldieDim` via absence of infinite `iSupIndep` chains. -/
@[grind =]
theorem Module.hasFiniteGoldieDim_iff :
    Module.HasFiniteGoldieDim R M ↔
      ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊥) ∧ iSupIndep f :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- An $R$-module $M$ with finite uniform dimension ($\mathrm{udim}_R(M) < \top$) has finite Goldie
dimension (`Module.HasFiniteGoldieDim`). -/
theorem Module.hasFiniteGoldieDim_of_uniformDim_lt_top
    (h : Module.uniformDim R M < ⊤) : Module.HasFiniteGoldieDim R M := by
  rw [Module.hasFiniteGoldieDim_iff]
  rintro ⟨f, hf_ne, hf_ind⟩
  rcases ENat.ne_top_iff_exists.mp h.ne with ⟨k, hk⟩
  have hk1 : Module.HasIndependentSubmodulesOfCard R M (k + 1) :=
    ⟨fun i ↦ f i.val, fun i ↦ hf_ne i.val, hf_ind.comp Fin.val_injective⟩
  have hle : ((k + 1 : ℕ) : ℕ∞) ≤ Module.uniformDim R M :=
    Module.le_uniformDim_of_hasIndependentSubmodulesOfCard hk1
  rw [← hk, Nat.cast_le] at hle
  omega

/-- Finite Goldie dimension transfers along injective $R$-linear maps. -/
theorem Module.HasFiniteGoldieDim.of_injective {f : N →ₗ[R] M} (hf : Function.Injective f)
    (hM : Module.HasFiniteGoldieDim R M) : Module.HasFiniteGoldieDim R N := by
  rw [Module.hasFiniteGoldieDim_iff] at hM ⊢
  rintro ⟨g, hg_ne, hg_ind⟩
  refine hM ⟨fun n ↦ (g n).map f, fun n hc ↦ hg_ne n ?_,
    LinearMap.iSupIndep_map f hf hg_ind⟩
  rw [eq_bot_iff]
  intro x hx
  have hfx : f x ∈ (⊥ : Submodule R M) := hc ▸ Submodule.mem_map_of_mem hx
  exact (Submodule.mem_bot R).mpr (hf (by rw [(Submodule.mem_bot R).mp hfx, map_zero]))

/-- Every submodule of a module with finite Goldie dimension has finite Goldie dimension. -/
theorem Submodule.hasFiniteGoldieDim (hM : Module.HasFiniteGoldieDim R M) (K : Submodule R M) :
    Module.HasFiniteGoldieDim R K :=
  hM.of_injective K.injective_subtype

/-- Finite Goldie dimension is preserved and reflected by $R$-linear equivalences. -/
theorem LinearEquiv.hasFiniteGoldieDim_iff (e : M ≃ₗ[R] N) :
    Module.HasFiniteGoldieDim R N ↔ Module.HasFiniteGoldieDim R M :=
  ⟨fun h ↦ h.of_injective e.injective, fun h ↦ h.of_injective e.symm.injective⟩

end IndependentSubmodulesAndUniformDimension

section FiniteGoldieDimOverRing

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Characterization of `Module.HasFiniteGoldieDim` over a ring in terms of prefix disjointness
$\forall n,\, f(n) \sqcap \bigsqcup_{k < n} f(k) = \bot$. -/
theorem Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot :
    Module.HasFiniteGoldieDim R M ↔
      ¬ ∃ f : ℕ → Submodule R M, (∀ n, f n ≠ ⊥) ∧ ∀ n, f n ⊓ (⨆ k < n, f k) = ⊥ := by
  rw [Module.hasFiniteGoldieDim_iff]
  simp_rw [iSupIndep_nat_iff]

/-- Every Noetherian $R$-module over a ring has finite Goldie dimension. -/
theorem Module.hasFiniteGoldieDim_of_isNoetherian [IsNoetherian R M] :
    Module.HasFiniteGoldieDim R M := by
  rw [Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot]
  rintro ⟨f, hf_ne, hf_disj⟩
  let chain : ℕ →o Submodule R M :=
    { toFun := fun n ↦ ⨆ k < n, f k
      monotone' := fun m n hmn ↦ biSup_mono fun k hk ↦ lt_of_lt_of_le hk hmn }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherian R M› chain
  have hfn_le : f n ≤ ⨆ k < n, f k := by
    have hle1 : f n ≤ chain (n + 1) :=
      le_iSup₂ (f := fun k (_ : k < n + 1) ↦ f k) n (Nat.lt_succ_self n)
    exact hle1.trans (hn (n + 1) (Nat.le_succ n)).symm.le
  exact hf_ne n (by rw [← inf_of_le_left hfn_le, hf_disj n])

end FiniteGoldieDimOverRing

section Witnesses

namespace Int

/-- The ring of integers $\mathbb{Z}$ is a uniform module over itself (`Module.IsUniform`). -/
instance isUniform : Module.IsUniform ℤ ℤ where
  nontrivial := inferInstance
  isEssential_of_ne_bot I hI := by
    rw [TauCeti.isEssential_iff]
    intro J hinf
    by_contra hJ
    obtain ⟨a, haI, ha0⟩ := (Submodule.ne_bot_iff I).mp hI
    obtain ⟨b, hbJ, hb0⟩ := (Submodule.ne_bot_iff J).mp hJ
    have habI : b * a ∈ I := I.smul_mem b haI
    have habJ : b * a ∈ J := by
      rw [mul_comm]
      exact J.smul_mem a hbJ
    have hab0 : b * a = 0 := (Submodule.mem_bot ℤ).mp (hinf ▸ ⟨habI, habJ⟩)
    exact mul_ne_zero hb0 ha0 hab0

end Int

/-- The ring of integers $\mathbb{Z}$ has left uniform dimension $1$. -/
theorem Int.leftUniformDim_eq_one : Ring.leftUniformDim ℤ = 1 := by
  rw [Ring.leftUniformDim_def, Module.uniformDim_eq_one_iff]
  exact Int.isUniform

/-- The $\mathbb{Z}$-module $\mathbb{Z}$ does not admit two disjoint nonzero submodules. -/
theorem Int.not_hasIndependentSubmodulesOfCard_two :
    ¬ Module.HasIndependentSubmodulesOfCard ℤ ℤ 2 := by
  intro h2
  have hle := Module.le_uniformDim_of_hasIndependentSubmodulesOfCard h2
  rw [← Ring.leftUniformDim_def, Int.leftUniformDim_eq_one] at hle
  exact absurd hle (by decide)

/-- The product $\mathbb{Z} \times \mathbb{Z}$ as a $\mathbb{Z}$-module admits two independent
nonzero submodules. -/
theorem hasIndependentSubmodulesOfCard_two_int_prod :
    Module.HasIndependentSubmodulesOfCard ℤ (ℤ × ℤ) 2 := by
  rw [Module.hasIndependentSubmodulesOfCard_two_iff]
  refine ⟨LinearMap.range (LinearMap.inl ℤ ℤ ℤ), LinearMap.range (LinearMap.inr ℤ ℤ ℤ),
    ?_, ?_, ?_⟩
  · rw [Submodule.ne_bot_iff]
    exact ⟨(1, 0), ⟨1, rfl⟩, by decide⟩
  · rw [Submodule.ne_bot_iff]
    exact ⟨(0, 1), ⟨1, rfl⟩, by decide⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro ⟨a, b⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have ha : a = 0 := (Prod.mk.inj hy).1.symm
    have hb : b = 0 := (Prod.mk.inj hx).2.symm
    simp [ha, hb]

/-- The $\mathbb{Z}$-module $\mathbb{Z} \times \mathbb{Z}$ is not uniform (`Module.IsUniform`). -/
theorem not_isUniform_int_prod : ¬ Module.IsUniform ℤ (ℤ × ℤ) := by
  rw [← Module.uniformDim_eq_one_iff]
  intro h1
  have hle :=
    Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
      hasIndependentSubmodulesOfCard_two_int_prod
  rw [h1] at hle
  exact absurd hle (by decide)

/-- The finitely supported sequence module $\mathbb{N} \to_0 \mathbb{Q}$ over $\mathbb{Q}$ fails to
have finite Goldie dimension (`Module.HasFiniteGoldieDim`). -/
theorem not_hasFiniteGoldieDim_finsupp_nat :
    ¬ Module.HasFiniteGoldieDim ℚ (ℕ →₀ ℚ) := by
  rw [Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot]
  push Not
  refine ⟨fun n ↦ LinearMap.range (Finsupp.lsingle n), fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [Submodule.ne_bot_iff]
    exact ⟨Finsupp.single n 1, ⟨1, rfl⟩, Finsupp.single_ne_zero.mpr one_ne_zero⟩
  · rw [eq_bot_iff]
    intro x ⟨hx_n, hx_lt⟩
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hx_n
    let evalN : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := FunLike.evalLinearMap ℚ (ℕ →₀ ℚ) n
    have hle : (⨆ k < n, LinearMap.range (Finsupp.lsingle (R := ℚ) (M := ℚ) k)) ≤
        LinearMap.ker evalN := by
      refine iSup₂_le fun k hk ↦ ?_
      rintro _ ⟨d, rfl⟩
      exact Finsupp.single_eq_of_ne hk.ne'
    have hc0 : c = 0 := by
      simpa [evalN] using hle hx_lt
    simp [hc0]

/-- Positive non-vacuity witness for `Module.IsUniform` on a nontrivial module. -/
example : ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module R M) (_ : Nontrivial M),
    Module.IsUniform R M :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance, Int.isUniform⟩

/-- Negative non-tautology witness for `Module.IsUniform` on a nontrivial module. -/
example : ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module R M) (_ : Nontrivial M),
    ¬ Module.IsUniform R M :=
  ⟨ℤ, ℤ × ℤ, inferInstance, inferInstance, inferInstance, inferInstance, not_isUniform_int_prod⟩

/-- Positive non-vacuity witness for `Module.HasFiniteGoldieDim` on a nontrivial module. -/
example : ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module R M) (_ : Nontrivial M),
    Module.HasFiniteGoldieDim R M :=
  ⟨ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.hasFiniteGoldieDim_of_isNoetherian⟩

/-- Negative non-tautology witness for `Module.HasFiniteGoldieDim` on a nontrivial module. -/
example : ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module R M) (_ : Nontrivial M),
    ¬ Module.HasFiniteGoldieDim R M :=
  ⟨ℚ, ℕ →₀ ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
    not_hasFiniteGoldieDim_finsupp_nat⟩

end Witnesses
