module

public import PaperLib.Algebra.Lie.FilippovAlgebra.Representation
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Takhtajan Cochain Complexes and Cohomology of Filippov Algebras

Theory of ambient Leibniz $n$-algebra cochains, skew-symmetric $n$-Lie cochains, the Takhtajan
coboundary operator $\partial_\rho$, Cartan calculus operators ($\iota_{\mathfrak{X}}$ and
$\mathcal{L}_{\mathfrak{X}}$), the coboundary identity $\partial_\rho \circ \partial_\rho = 0$,
and Takhtajan cohomology modules of Filippov algebras with coefficients in a Kasymov
representation, proved under standard Lean axioms.

Co-degree convention: index `k : ℕ` represents Takhtajan cochain degree `m = k + 1 ≥ 1`, i.e.
cochains taking `k` exterior-power arguments in `⋀[R]^(n - 1) L` followed by one final argument
in `L`.

## Main declarations
- `Algebra.FilippovCohomology.AmbientCochain`, `Algebra.FilippovCohomology.skewCochainSubmodule`,
  `Algebra.FilippovCohomology.SkewCochain`
- `Algebra.FilippovCohomology.cochainOneEquiv`,
  `Algebra.FilippovCohomology.skewCochainAlternatingEquiv`,
  `Algebra.FilippovCohomology.skewCochainExteriorEquiv`,
  `Algebra.FilippovCohomology.cochainTwoEquiv`
- `Algebra.FilippovCohomology.coboundary`, `Algebra.FilippovCohomology.coboundary_snoc_ιMulti`,
  `Algebra.FilippovCohomology.mapsTo_skewCochain`, `Algebra.FilippovCohomology.skewCoboundary`
- `Algebra.FilippovCohomology.contraction`, `Algebra.FilippovCohomology.lieDerivative`,
  `Algebra.FilippovCohomology.contraction_coboundary_add_coboundary_contraction`,
  `Algebra.FilippovCohomology.lieDerivative_coboundary_comm`,
  `Algebra.FilippovCohomology.coboundary_comp_coboundary`,
  `Algebra.FilippovCohomology.skewCoboundary_comp_skewCoboundary`
- `Algebra.FilippovCohomology.cocycles`, `Algebra.FilippovCohomology.coboundaries`,
  `Algebra.FilippovCohomology.cohomology`, `Algebra.FilippovCohomology.cocyclesOneAdjointEquiv`

## References

* Shuai Hou, Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*, arXiv:2108.04407
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Algebra.FilippovCohomology

/-! ### 1. Tuple Helpers, Ambient Cochains, and Skew-Symmetric $n$-Lie Cochains -/

private abbrev snoc₀ {m : ℕ} {α : Type*} (X : Fin m → α) (x : α) : Fin (m + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) X x

private abbrev cons₀ {m : ℕ} {α : Type*} (x : α) (X : Fin m → α) : Fin (m + 1) → α :=
  Fin.cons (α := fun _ ↦ α) x X

private abbrev rem₀ {m : ℕ} {α : Type*} (j : Fin (m + 1)) (X : Fin (m + 1) → α) : Fin m → α :=
  j.removeNth (α := fun _ ↦ α) X

private theorem snoc₀_update_castSucc {m : ℕ} {α : Type*} {d₁ : DecidableEq (Fin m)}
    {d₂ : DecidableEq (Fin (m + 1))} (X : Fin m → α) (w : α) (i : Fin m) (a : α) :
    @Function.update _ _ d₂ (snoc₀ X w) i.castSucc a =
      snoc₀ (@Function.update _ _ d₁ X i a) w := by
  cases Subsingleton.elim d₁ inferInstance; cases Subsingleton.elim d₂ inferInstance
  ext j; refine Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne.symm]) (fun t ↦ ?_) j
  rcases eq_or_ne t i with rfl | hti <;> simp [*, (Fin.castSucc_injective m).ne]

private theorem cons₀_update_zero {m : ℕ} {α : Type*} {d : DecidableEq (Fin (m + 1))}
    (x : α) (X : Fin m → α) (a : α) :
    @Function.update _ _ d (cons₀ x X) 0 a = cons₀ a X := by
  cases Subsingleton.elim d inferInstance; ext j; cases j using Fin.cases <;> simp

private theorem castSucc_rem₀_snoc₀ {q : ℕ} {α : Type*} (j : Fin (q + 1))
    (X : Fin (q + 1) → α) (w : α) :
    rem₀ j.castSucc (snoc₀ X w) = snoc₀ (rem₀ j X) w := by
  dsimp only [rem₀, snoc₀]; ext t; refine Fin.lastCases ?_ (fun r ↦ ?_) t
  · simp [Fin.removeNth,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))]
  · rcases lt_or_ge r.castSucc j with hlt | hge
    · simp [Fin.removeNth, Fin.succAbove_of_castSucc_lt _ _ hlt,
        Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hlt)]
    · rw [Fin.snoc_castSucc]; simp only [Fin.removeNth, Fin.succAbove_of_le_castSucc _ _ hge,
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hge),
        ← Fin.castSucc_succ, Fin.snoc_castSucc]

private theorem rem₀_update_succAbove {q : ℕ} {α : Type*} {d₁ : DecidableEq (Fin (q + 1))}
    {d₂ : DecidableEq (Fin q)} (j : Fin (q + 1)) (t : Fin q) (X : Fin (q + 1) → α) (a : α) :
    rem₀ j (@Function.update _ _ d₁ X (j.succAbove t) a) =
      @Function.update _ _ d₂ (rem₀ j X) t a := by
  cases Subsingleton.elim d₁ inferInstance; cases Subsingleton.elim d₂ inferInstance
  ext s; rcases eq_or_ne s t with rfl | hst <;>
    simp [Fin.removeNth, *, (Fin.succAbove_right_injective).ne]

/-- Leading `(n - 1)`-tuple of `u : Fin n → α` when `1 ≤ n`. -/
@[expose]
def initTuple {n : ℕ} {α : Type*} (hn : 1 ≤ n) (u : Fin n → α) : Fin (n - 1) → α :=
  fun i ↦ u ⟨i.val, by omega⟩

/-- Final entry of `u : Fin n → α` when `1 ≤ n`. -/
@[expose]
def lastElem {n : ℕ} {α : Type*} (hn : 1 ≤ n) (u : Fin n → α) : α :=
  u ⟨n - 1, by omega⟩

@[simp]
theorem initTuple_succ {q : ℕ} {α : Type*} (hn : 1 ≤ q + 1) (u : Fin (q + 1) → α) :
    initTuple hn u = Fin.init u := rfl

@[simp]
theorem lastElem_succ {q : ℕ} {α : Type*} (hn : 1 ≤ q + 1) (u : Fin (q + 1) → α) :
    lastElem hn u = u (Fin.last q) := rfl

/-- Ambient Takhtajan `(k + 1)`-cochain module
`(Fin k → ⋀[R]^(n - 1) L) →ₘₗ[R] (L →ₗ[R] V)`, representing
$C_{\mathrm{Leib}}^{k+1}(L; V)$. -/
abbrev AmbientCochain (R : Type*) (n : ℕ) (L V : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] (k : ℕ) :=
  (Fin k → ⋀[R]^(n - 1) L) →ₘₗ[R] (L →ₗ[R] V)

private theorem ambientCochain_succ_ext_ιMulti {R : Type*} {q k : ℕ} {L V : Type*}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {f g : AmbientCochain R (q + 1) L V (k + 1)}
    (h : ∀ (X : Fin k → ⋀[R]^q L) (u : Fin q → L) (z : L),
      f (snoc₀ X (exteriorPower.ιMulti R q u)) z =
        g (snoc₀ X (exteriorPower.ιMulti R q u)) z) : f = g := by
  rw [← MultilinearMap.uncurry_curryRight f, ← MultilinearMap.uncurry_curryRight g]
  congr 1; ext X : 1
  exact exteriorPower.linearMap_ext (AlternatingMap.ext fun u ↦ LinearMap.ext fun z ↦ h X u z)

/-- `R`-submodule $C^{k+1}(L; V) \subseteq C_{\mathrm{Leib}}^{k+1}(L; V)$ of skew-symmetric
$n$-Lie `(k + 1)`-cochains: all ambient cochains at `k = 0`, and cochains alternating in the
trailing `n` arguments in `L` at `k = r + 1`. -/
def skewCochainSubmodule (R : Type*) (n : ℕ) (L V : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] :
    (k : ℕ) → Submodule R (AmbientCochain R n L V k)
  | 0 => ⊤
  | r + 1 =>
    { carrier := {f | ∀ (X : Fin r → ⋀[R]^(n - 1) L) (u : Fin n → L) (a b : Fin n),
        u a = u b → a ≠ b →
          f (snoc₀ X (exteriorPower.ιMulti R (n - 1) (initTuple a.pos u))) (lastElem a.pos u) = 0}
      zero_mem' := fun _ _ _ _ _ _ ↦ rfl
      add_mem' := fun hf hg X u a b hab hne ↦ by simp [hf X u a b hab hne, hg X u a b hab hne]
      smul_mem' := fun c _ hf X u a b hab hne ↦ by simp [hf X u a b hab hne] }

/-- Module of skew-symmetric $n$-Lie `(k + 1)`-cochains $C^{k+1}(L; V)$. -/
@[expose]
def SkewCochain (R : Type*) (n : ℕ) (L V : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] (k : ℕ) : Type _ :=
  ↥(skewCochainSubmodule R n L V k)

/-- Additive group structure on skew-symmetric $n$-Lie `(k + 1)`-cochains. -/
instance instAddCommGroupSkewCochain (R : Type*) (n : ℕ) (L V : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] (k : ℕ) :
    AddCommGroup (SkewCochain R n L V k) :=
  (skewCochainSubmodule R n L V k).addCommGroup

/-- `R`-module structure on skew-symmetric $n$-Lie `(k + 1)`-cochains. -/
instance instModuleSkewCochain (R : Type*) (n : ℕ) (L V : Type*)
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] (k : ℕ) :
    Module R (SkewCochain R n L V k) :=
  (skewCochainSubmodule R n L V k).module

@[simp]
theorem mem_skewCochainSubmodule_zero {R : Type*} {n : ℕ} {L V : Type*}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    (f : AmbientCochain R n L V 0) : f ∈ skewCochainSubmodule R n L V 0 := Submodule.mem_top

/-- Membership criterion for `skewCochainSubmodule R n L V (r + 1)` (`m = r + 2 ≥ 2`). -/
theorem mem_skewCochainSubmodule_succ {R : Type*} {n : ℕ} {L V : Type*}
    [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {r : ℕ} {f : AmbientCochain R n L V (r + 1)} :
    f ∈ skewCochainSubmodule R n L V (r + 1) ↔
      ∀ (X : Fin r → ⋀[R]^(n - 1) L) (u : Fin n → L) (a b : Fin n), u a = u b → a ≠ b →
        f (Fin.snoc (α := fun _ ↦ ⋀[R]^(n - 1) L) X
          (exteriorPower.ιMulti R (n - 1) (initTuple a.pos u))) (lastElem a.pos u) = 0 := Iff.rfl

section CochainIsomorphisms
variable (R : Type*) (L V : Type*)
  [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Canonical `R`-linear isomorphism $C^1(L; V) \simeq_R \mathrm{Hom}_R(L, V)$. -/
def cochainOneEquiv (n : ℕ) : SkewCochain R n L V 0 ≃ₗ[R] (L →ₗ[R] V) where
  toFun f := f.val ![]
  invFun g := ⟨{ toFun := fun _ ↦ g, map_update_add' := fun _ i _ _ ↦ i.elim0,
                 map_update_smul' := fun _ i _ _ ↦ i.elim0 }, Submodule.mem_top⟩
  left_inv f := Subtype.ext <| MultilinearMap.ext fun X ↦ by rw [Subsingleton.elim X ![]]; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem cochainOneEquiv_apply (n : ℕ) (f : SkewCochain R n L V 0) (x : L) :
    cochainOneEquiv R L V n f x = f.val ![] x := by rfl

@[simp, grind =]
theorem cochainOneEquiv_symm_apply (n : ℕ) (g : L →ₗ[R] V) (X : Fin 0 → ⋀[R]^(n - 1) L) (x : L) :
    ((cochainOneEquiv R L V n).symm g).val X x = g x := by rfl

private def skewToAlternatingSucc {q r : ℕ} (f : SkewCochain R (q + 1) L V (r + 1)) :
    (Fin r → ⋀[R]^q L) →ₘₗ[R] (L [⋀^Fin (q + 1)]→ₗ[R] V) where
  toFun X :=
    let M : (Fin (q + 1) → L) →ₘₗ[R] V :=
      ((f.val.curryRight X).compMultilinearMap
        (exteriorPower.ιMulti R q).toMultilinearMap).uncurryRight
    { toMultilinearMap := M
      map_eq_zero_of_eq' := fun u a b hab hne ↦ by
        change M u = 0; rw [MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
          MultilinearMap.curryRight_apply]; exact f.property X u a b hab hne }
  map_update_add' X i A B := AlternatingMap.ext fun u ↦ by
    change f.val (snoc₀ (Function.update X i (A + B)) _) (u (Fin.last q)) =
      f.val (snoc₀ (Function.update X i A) _) _ + f.val (snoc₀ (Function.update X i B) _) _
    rw [← snoc₀_update_castSucc, ← snoc₀_update_castSucc, ← snoc₀_update_castSucc,
      f.val.map_update_add, LinearMap.add_apply]
  map_update_smul' X i c A := AlternatingMap.ext fun u ↦ by
    change f.val (snoc₀ (Function.update X i (c • A)) _) (u (Fin.last q)) =
      c • f.val (snoc₀ (Function.update X i A) _) (u (Fin.last q))
    simp only [← snoc₀_update_castSucc, f.val.map_update_smul, RingHom.id_apply,
      LinearMap.smul_apply]

@[simp]
private theorem skewToAlternatingSucc_apply {q r : ℕ} (f : SkewCochain R (q + 1) L V (r + 1))
    (X : Fin r → ⋀[R]^q L) (u : Fin (q + 1) → L) :
    skewToAlternatingSucc R L V f X u =
      f.val (snoc₀ X (exteriorPower.ιMulti R q (Fin.init u))) (u (Fin.last q)) := rfl

private def alternatingCurrySnoc {q : ℕ} (ω : L [⋀^Fin (q + 1)]→ₗ[R] V) (z : L) :
    L [⋀^Fin q]→ₗ[R] V where
  toMultilinearMap :=
    { toFun := fun w ↦ ω (snoc₀ w z)
      map_update_add' := fun w i a b ↦ by
        simpa only [snoc₀_update_castSucc] using ω.map_update_add (snoc₀ w z) i.castSucc a b
      map_update_smul' := fun w i c a ↦ by
        simpa only [snoc₀_update_castSucc, RingHom.id_apply] using
          ω.map_update_smul (snoc₀ w z) i.castSucc c a }
  map_eq_zero_of_eq' w i j hij hne :=
    ω.map_eq_zero_of_eq (snoc₀ w z) (by simpa using hij) ((Fin.castSucc_injective q).ne hne)

@[simp]
private theorem alternatingCurrySnoc_apply {q : ℕ} (ω : L [⋀^Fin (q + 1)]→ₗ[R] V) (z : L)
    (w : Fin q → L) : alternatingCurrySnoc R L V ω z w = ω (snoc₀ w z) := rfl

private noncomputable def alternatingLiftLast {q : ℕ} :
    (L [⋀^Fin (q + 1)]→ₗ[R] V) →ₗ[R] (⋀[R]^q L →ₗ[R] L →ₗ[R] V) where
  toFun ω := LinearMap.flip
    { toFun := fun z ↦ exteriorPower.alternatingMapLinearEquiv (alternatingCurrySnoc R L V ω z)
      map_add' := fun z₁ z₂ ↦ exteriorPower.linearMap_ext <| AlternatingMap.ext fun w ↦ by
        simpa only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, alternatingCurrySnoc_apply,
          Fin.update_snoc_last] using ω.map_update_add (snoc₀ w 0) (Fin.last q) z₁ z₂
      map_smul' := fun c z ↦ exteriorPower.linearMap_ext <| AlternatingMap.ext fun w ↦ by
        simpa only [LinearMap.compAlternatingMap_apply, LinearMap.smul_apply, RingHom.id_apply,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, alternatingCurrySnoc_apply,
          Fin.update_snoc_last] using ω.map_update_smul (snoc₀ w 0) (Fin.last q) c z }
  map_add' ω₁ ω₂ := LinearMap.ext fun W ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have hadd : alternatingCurrySnoc R L V (ω₁ + ω₂) z =
      alternatingCurrySnoc R L V ω₁ z + alternatingCurrySnoc R L V ω₂ z := by ext; rfl
    rw [hadd, map_add, LinearMap.add_apply]
  map_smul' c ω := LinearMap.ext fun W ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.flip_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    have hsmul : alternatingCurrySnoc R L V (c • ω) z = c • alternatingCurrySnoc R L V ω z := by
      ext; rfl
    rw [hsmul, map_smul, LinearMap.smul_apply]

@[simp]
private theorem alternatingLiftLast_ιMulti {q : ℕ} (ω : L [⋀^Fin (q + 1)]→ₗ[R] V)
    (w : Fin q → L) (z : L) :
    alternatingLiftLast R L V ω (exteriorPower.ιMulti R q w) z = ω (snoc₀ w z) := by
  simp [alternatingLiftLast]

private noncomputable def skewOfAlternatingSucc {q r : ℕ}
    (g : (Fin r → ⋀[R]^q L) →ₘₗ[R] (L [⋀^Fin (q + 1)]→ₗ[R] V)) :
    SkewCochain R (q + 1) L V (r + 1) :=
  ⟨((alternatingLiftLast R L V).compMultilinearMap g).uncurryRight, fun X u a b hab hne ↦ by
    simp only [MultilinearMap.uncurryRight_apply, LinearMap.compMultilinearMap_apply,
      Fin.init_snoc, Fin.snoc_last]
    change alternatingLiftLast R L V (g X) (exteriorPower.ιMulti R q (Fin.init u))
      (u (Fin.last q)) = 0
    rw [alternatingLiftLast_ιMulti]
    exact (congrArg (g X) (Fin.snoc_init_self u)).trans ((g X).map_eq_zero_of_eq u hab hne)⟩

@[simp]
private theorem skewOfAlternatingSucc_snoc_ιMulti {q r : ℕ}
    (g : (Fin r → ⋀[R]^q L) →ₘₗ[R] (L [⋀^Fin (q + 1)]→ₗ[R] V))
    (X : Fin r → ⋀[R]^q L) (w : Fin q → L) (z : L) :
    (skewOfAlternatingSucc R L V g).val (snoc₀ X (exteriorPower.ιMulti R q w)) z =
      g X (snoc₀ w z) := by simp [skewOfAlternatingSucc]

/-- Identification of `SkewCochain R n L V (r + 1)` (`1 ≤ n`) with multilinear maps in `r` copies
of `⋀[R]^(n - 1) L` valued in `L [⋀^Fin n]→ₗ[R] V`. -/
noncomputable def skewCochainAlternatingEquiv : {n : ℕ} → (hn : 1 ≤ n) → (r : ℕ) →
    SkewCochain R n L V (r + 1) ≃ₗ[R]
      ((Fin r → ⋀[R]^(n - 1) L) →ₘₗ[R] (L [⋀^Fin n]→ₗ[R] V))
  | 0, hn, _ => absurd hn (by omega)
  | q + 1, _, r =>
    { toFun := skewToAlternatingSucc R L V
      invFun := skewOfAlternatingSucc R L V
      left_inv := fun f ↦ Subtype.ext <| ambientCochain_succ_ext_ιMulti fun X w z ↦ by
        rw [skewOfAlternatingSucc_snoc_ιMulti, skewToAlternatingSucc_apply]
        simp [Fin.init_snoc, Fin.snoc_last]
      right_inv := fun g ↦ MultilinearMap.ext fun X ↦ AlternatingMap.ext fun u ↦ by
        let g' : (Fin r → ⋀[R]^q L) →ₘₗ[R] (L [⋀^Fin (q + 1)]→ₗ[R] V) := g
        change skewToAlternatingSucc R L V (skewOfAlternatingSucc R L V g') X u = g' X u
        rw [skewToAlternatingSucc_apply, skewOfAlternatingSucc_snoc_ιMulti]
        exact congrArg (g' X) (Fin.snoc_init_self u)
      map_add' := fun _ _ ↦ MultilinearMap.ext fun _ ↦ AlternatingMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ MultilinearMap.ext fun _ ↦ AlternatingMap.ext fun _ ↦ rfl }

/-- Identification of `SkewCochain R n L V (r + 1)` (`1 ≤ n`) with multilinear maps in `r` copies
of `⋀[R]^(n - 1) L` valued in `⋀[R]^n L →ₗ[R] V`. -/
noncomputable def skewCochainExteriorEquiv {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    SkewCochain R n L V (r + 1) ≃ₗ[R]
      ((Fin r → ⋀[R]^(n - 1) L) →ₘₗ[R] (⋀[R]^n L →ₗ[R] V)) :=
  (skewCochainAlternatingEquiv R L V hn r).trans
    { toFun := (exteriorPower.alternatingMapLinearEquiv (R := R) (M := L) (N := V)
        (n := n)).toLinearMap.compMultilinearMap
      invFun := (exteriorPower.alternatingMapLinearEquiv (R := R) (M := L) (N := V)
        (n := n)).symm.toLinearMap.compMultilinearMap
      left_inv := fun _ ↦ MultilinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ MultilinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ MultilinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ MultilinearMap.ext fun _ ↦ by simp }

/-- Canonical `R`-linear isomorphism $C^2(L; V) \simeq_R (L [\bigwedge^{\mathrm{Fin}\,n}]\to_R V)$
when `1 ≤ n`. -/
noncomputable def cochainTwoEquiv {n : ℕ} (hn : 1 ≤ n) :
    SkewCochain R n L V 1 ≃ₗ[R] (L [⋀^Fin n]→ₗ[R] V) :=
  (skewCochainAlternatingEquiv R L V hn 0).trans
    { toFun := fun g ↦ g ![]
      invFun := fun ω ↦ { toFun := fun _ ↦ ω, map_update_add' := fun _ i _ _ ↦ i.elim0,
                          map_update_smul' := fun _ i _ _ ↦ i.elim0 }
      left_inv := fun g ↦ MultilinearMap.ext fun X ↦ by rw [Subsingleton.elim X ![]]; rfl
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =]
theorem cochainTwoEquiv_apply {n : ℕ} (hn : 1 ≤ n) (f : SkewCochain R n L V 1) (u : Fin n → L) :
    cochainTwoEquiv R L V hn f u =
      f.val ![exteriorPower.ιMulti R (n - 1) (initTuple hn u)] (lastElem hn u) := by
  rcases n with _ | q
  · omega
  · exact congrArg (f.val · (lastElem hn u)) (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)

end CochainIsomorphisms

/-! ### 2. Takhtajan Coboundary Operator and Skew-Symmetric Subcomplex Preservation -/

section CoboundaryHelpers
variable {R : Type*} {L V : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

private def precompEnd (D : L →ₗ[R] L) : (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V) where
  toFun h := h.comp D; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def postcompEnd (E : V →ₗ[R] V) : (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V) where
  toFun h := E.comp h; map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

private def sumUncurryMidEnd {n : ℕ} (k : ℕ) (s : Fin (k + 1) → R)
    (φ : ⋀[R]^(n - 1) L →ₗ[R] (L →ₗ[R] V) →ₗ[R] (L →ₗ[R] V)) :
    AmbientCochain R n L V k →ₗ[R] AmbientCochain R n L V (k + 1) where
  toFun f := ∑ j : Fin (k + 1), s j • LinearMap.uncurryMid j
    { toFun := fun A ↦ (φ A).compMultilinearMap f
      map_add' := fun _ _ ↦ MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [map_add]
      map_smul' := fun _ _ ↦ MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [map_smul] }
  map_add' _ _ := MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c _ := MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [RingHom.id_apply, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
      Finset.sum_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.uncurryMid_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compMultilinearMap_apply, map_smul,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm (s j) c _

private def coboundaryDUncurryAux {p : ℕ} [FilippovAlgebra R (p + 2) L]
    (ρ : FilippovRepresentation R (p + 2) L V) (h : L →ₗ[R] V) (z : L) :
    L →ₗ[R] L [⋀^Fin p]→ₗ[R] V where
  toFun u₀ := (LinearMap.applyₗ (h u₀)).compAlternatingMap
    (alternatingCurrySnoc R L (Module.End R V) ρ.toAlternatingMap z)
  map_add' _ _ := AlternatingMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := AlternatingMap.ext fun _ ↦ by simp [map_smul]

@[simp]
private theorem coboundaryDUncurryAux_apply {p : ℕ} [FilippovAlgebra R (p + 2) L]
    (ρ : FilippovRepresentation R (p + 2) L V) (h : L →ₗ[R] V) (z u₀ : L) (w : Fin p → L) :
    coboundaryDUncurryAux ρ h z u₀ w = ρ.toAlternatingMap (snoc₀ w z) (h u₀) := rfl

private noncomputable def coboundaryDTailLinear {p : ℕ} [FilippovAlgebra R (p + 2) L]
    (ρ : FilippovRepresentation R (p + 2) L V) (k : ℕ) :
    (L →ₗ[R] V) →ₗ[R] (⋀[R]^(p + 1) L →ₗ[R] L →ₗ[R] V) where
  toFun h := LinearMap.flip
    { toFun := fun z ↦ exteriorPower.alternatingMapLinearEquiv
        ((-1 : R) ^ (k + p + 1) •
          AlternatingMap.alternatizeUncurryFin (coboundaryDUncurryAux ρ h z))
      map_add' := fun z₁ z₂ ↦ exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦ by
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.add_apply,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, FunLike.coe_smul, Pi.smul_apply,
          ← smul_add, AlternatingMap.alternatizeUncurryFin_apply, ← Finset.sum_add_distrib,
          coboundaryDUncurryAux_apply]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
        simpa only [Fin.update_snoc_last, LinearMap.add_apply] using
          congr($(ρ.toAlternatingMap.map_update_add (snoc₀ (i.removeNth u) 0)
            (Fin.last p) z₁ z₂) (h (u i)))
      map_smul' := fun c z ↦ exteriorPower.linearMap_ext <| AlternatingMap.ext fun u ↦ by
        simp only [LinearMap.compAlternatingMap_apply, RingHom.id_apply, LinearMap.smul_apply,
          exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, FunLike.coe_smul, Pi.smul_apply,
          AlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum, coboundaryDUncurryAux_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_comm c]; congr 1; rw [smul_comm c]; congr 1
        simpa only [Fin.update_snoc_last, LinearMap.smul_apply] using
          congr($(ρ.toAlternatingMap.map_update_smul (snoc₀ (i.removeNth u) 0)
            (Fin.last p) c z) (h (u i))) }
  map_add' h₁ h₂ := LinearMap.ext fun W ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.add_apply, LinearMap.flip_apply, LinearMap.coe_mk, AddHom.coe_mk]
    have haux : coboundaryDUncurryAux ρ (h₁ + h₂) z =
      coboundaryDUncurryAux ρ h₁ z + coboundaryDUncurryAux ρ h₂ z := by ext; simp [map_add]
    rw [haux, AlternatingMap.alternatizeUncurryFin_add, smul_add, map_add, LinearMap.add_apply]
  map_smul' c h := LinearMap.ext fun W ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.flip_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    have haux : coboundaryDUncurryAux ρ (c • h) z = c • coboundaryDUncurryAux ρ h z := by
      ext; simp [map_smul]
    rw [haux, AlternatingMap.alternatizeUncurryFin_smul, smul_comm _ c, map_smul,
      LinearMap.smul_apply]

private theorem coboundaryDTailLinear_ιMulti {p : ℕ} [FilippovAlgebra R (p + 2) L]
    (ρ : FilippovRepresentation R (p + 2) L V) (k : ℕ) (h : L →ₗ[R] V)
    (u : Fin (p + 1) → L) (z : L) :
    coboundaryDTailLinear ρ k h (exteriorPower.ιMulti R (p + 1) u) z =
      ∑ i : Fin (p + 1), (-1 : R) ^ (k + (p + 1 - i.val)) •
        ρ.toAlternatingMap (snoc₀ (i.removeNth u) z) (h (u i)) := by
  simp only [coboundaryDTailLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.flip_apply,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, FunLike.coe_smul, Pi.smul_apply,
    AlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum, coboundaryDUncurryAux_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul R]; push_cast; rw [smul_smul, ← pow_add]
  have hexp : k + p + 1 + i.val = 2 * i.val + (k + (p + 1 - i.val)) := by omega
  rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

end CoboundaryHelpers

section Coboundary
variable {R : Type*} {n : ℕ} {L V : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Interior contraction $\iota_{\mathfrak{X}} : C_{\mathrm{Leib}}^{k+2}(L; V) \to
C_{\mathrm{Leib}}^{k+1}(L; V)$ prepending `X` in the leading exterior slot. -/
def contraction (k : ℕ) (X : ⋀[R]^(n - 1) L) :
    AmbientCochain R n L V (k + 1) →ₗ[R] AmbientCochain R n L V k where
  toFun f := f.curryLeft X; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =]
theorem contraction_apply (k : ℕ) (X : ⋀[R]^(n - 1) L) (f : AmbientCochain R n L V (k + 1))
    (Y : Fin k → ⋀[R]^(n - 1) L) (z : L) :
    contraction k X f Y z = f (Fin.cons (α := fun _ ↦ ⋀[R]^(n - 1) L) X Y) z := by rfl

private theorem ext_contraction {k : ℕ} {f g : AmbientCochain R n L V (k + 1)}
    (h : ∀ X, contraction k X f = contraction k X g) : f = g :=
  MultilinearMap.ext fun Y ↦ LinearMap.ext fun z ↦ by
    simpa only [contraction_apply, Fin.cons_self_tail] using congr($(h (Y 0)) (Fin.tail Y) z)

private def contractionLinear (k : ℕ) (f : AmbientCochain R n L V (k + 1)) :
    ⋀[R]^(n - 1) L →ₗ[R] AmbientCochain R n L V k where
  toFun X := contraction k X f
  map_add' X₁ X₂ := MultilinearMap.ext fun Y ↦ LinearMap.ext fun z ↦ by
    simpa only [cons₀_update_zero, LinearMap.add_apply, add_apply, contraction_apply] using
      congr($(f.map_update_add (cons₀ 0 Y) 0 X₁ X₂) z)
  map_smul' c X := MultilinearMap.ext fun Y ↦ LinearMap.ext fun z ↦ by
    simpa only [cons₀_update_zero, LinearMap.smul_apply, smul_apply, RingHom.id_apply,
      contraction_apply] using congr($(f.map_update_smul (cons₀ 0 Y) 0 c X) z)

variable [FilippovAlgebra R n L]

private noncomputable def coboundaryAPiece (k : ℕ) (j : Fin (k + 1)) (s₀ : Fin k)
    (f : AmbientCochain R n L V k) : AmbientCochain R n L V (k + 1) :=
  LinearMap.uncurryMid j
    { toFun := fun A ↦ f.compLinearMap
        (Function.update (fun _ : Fin k ↦ LinearMap.id) s₀ (FilippovAlgebra.fundamentalMul R n L A))
      map_add' := fun A₁ A₂ ↦ MultilinearMap.ext fun Y ↦ by
        have hupd (B : ⋀[R]^(n - 1) L) : (fun q ↦ Function.update (fun _ : Fin k ↦ LinearMap.id) s₀
            (FilippovAlgebra.fundamentalMul R n L B) q (Y q)) =
            Function.update Y s₀ (FilippovAlgebra.fundamentalMul R n L B (Y s₀)) := by
          ext q; rcases eq_or_ne q s₀ with rfl | hq <;> simp [*]
        change f _ = f _ + f _
        rw [hupd, hupd, hupd, map_add, LinearMap.add_apply, f.map_update_add]
      map_smul' := fun c A ↦ MultilinearMap.ext fun Y ↦ by
        have hupd (B : ⋀[R]^(n - 1) L) : (fun q ↦ Function.update (fun _ : Fin k ↦ LinearMap.id) s₀
            (FilippovAlgebra.fundamentalMul R n L B) q (Y q)) =
            Function.update Y s₀ (FilippovAlgebra.fundamentalMul R n L B (Y s₀)) := by
          ext q; rcases eq_or_ne q s₀ with rfl | hq <;> simp [*]
        change f _ = c • f _
        rw [hupd, hupd, map_smul, LinearMap.smul_apply, f.map_update_smul, RingHom.id_apply] }

private theorem coboundaryAPiece_apply (k : ℕ) (j : Fin (k + 1)) (s₀ : Fin k)
    (f : AmbientCochain R n L V k) (X : Fin (k + 1) → ⋀[R]^(n - 1) L) (z : L) :
    coboundaryAPiece k j s₀ f X z = f (rem₀ j (Function.update X (j.succAbove s₀)
      (FilippovAlgebra.fundamentalMul R n L (X j) (X (j.succAbove s₀))))) z := by
  simp only [coboundaryAPiece, LinearMap.uncurryMid_apply, LinearMap.coe_mk, AddHom.coe_mk,
    MultilinearMap.compLinearMap_apply]
  refine congrArg (f · z) (funext fun q ↦ ?_)
  rcases eq_or_ne q s₀ with rfl | hq <;> simp [Fin.removeNth, *]

private noncomputable def coboundaryA (k : ℕ) :
    AmbientCochain R n L V k →ₗ[R] AmbientCochain R n L V (k + 1) where
  toFun f := ∑ j : Fin (k + 1), ∑ s₀ ∈ Finset.univ.filter (fun s₀ : Fin k ↦ j < j.succAbove s₀),
    (-1 : R) ^ (j.val + 1) • coboundaryAPiece k j s₀ f
  map_add' _ _ := MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [coboundaryAPiece_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [RingHom.id_apply, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, coboundaryAPiece_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦
      smul_comm ((-1 : R) ^ (j.val + 1)) c _

private theorem coboundaryA_apply (k : ℕ) (f : AmbientCochain R n L V k)
    (X : Fin (k + 1) → ⋀[R]^(n - 1) L) (z : L) :
    coboundaryA k f X z = ∑ j : Fin (k + 1), ∑ r ∈ Finset.univ.filter (j < ·),
      (-1 : R) ^ (j.val + 1) •
        f (rem₀ j (Function.update X r (FilippovAlgebra.fundamentalMul R n L (X j) (X r)))) z := by
  simp only [coboundaryA, LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    coboundaryAPiece_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_bij (fun s₀ _ ↦ j.succAbove s₀)
    (fun _ hs₀ ↦ by simpa using hs₀) (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_
    (fun _ _ ↦ rfl)
  intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
  obtain ⟨s₀, rfl⟩ := Fin.exists_succAbove_eq hr.ne.symm; exact ⟨s₀, by simp [hr], rfl⟩

private noncomputable def coboundaryB (k : ℕ) :
    AmbientCochain R n L V k →ₗ[R] AmbientCochain R n L V (k + 1) :=
  sumUncurryMidEnd k (fun j ↦ (-1 : R) ^ (j.val + 1))
    ((LinearMap.llcomp R L L V).flip.comp (FilippovAlgebra.adExterior R n L))

private theorem coboundaryB_apply (k : ℕ) (f : AmbientCochain R n L V k)
    (X : Fin (k + 1) → ⋀[R]^(n - 1) L) (z : L) :
    coboundaryB k f X z = ∑ j : Fin (k + 1), (-1 : R) ^ (j.val + 1) •
      f (rem₀ j X) (FilippovAlgebra.adExterior R n L (X j) z) := by
  simp [coboundaryB, sumUncurryMidEnd]

private noncomputable def coboundaryC (ρ : FilippovRepresentation R n L V) (k : ℕ) :
    AmbientCochain R n L V k →ₗ[R] AmbientCochain R n L V (k + 1) :=
  sumUncurryMidEnd k (fun j ↦ (-1 : R) ^ j.val) ((LinearMap.llcomp R L V V).comp ρ.exteriorAct)

private theorem coboundaryC_apply (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (f : AmbientCochain R n L V k) (X : Fin (k + 1) → ⋀[R]^(n - 1) L) (z : L) :
    coboundaryC ρ k f X z =
      ∑ j : Fin (k + 1), (-1 : R) ^ j.val • ρ.exteriorAct (X j) (f (rem₀ j X) z) := by
  simp [coboundaryC, sumUncurryMidEnd]

private noncomputable def coboundaryD : {n : ℕ} → [FilippovAlgebra R n L] →
    (ρ : FilippovRepresentation R n L V) → (k : ℕ) →
      AmbientCochain R n L V k →ₗ[R] AmbientCochain R n L V (k + 1)
  | 0, _, _, _ => 0
  | 1, _, _, _ => 0
  | _ + 2, _, ρ, k =>
    { toFun := fun f ↦ ((coboundaryDTailLinear ρ k).compMultilinearMap f).uncurryRight
      map_add' := fun _ _ ↦ MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by simp }

private theorem coboundaryD_succ_snoc_ιMulti {p : ℕ} [FilippovAlgebra R (p + 2) L]
    (ρ : FilippovRepresentation R (p + 2) L V) (k : ℕ) (f : AmbientCochain R (p + 2) L V k)
    (X : Fin k → ⋀[R]^(p + 1) L) (u : Fin (p + 1) → L) (z : L) :
    coboundaryD ρ k f (snoc₀ X (exteriorPower.ιMulti R (p + 1) u)) z =
      ∑ i : Fin (p + 1), (-1 : R) ^ (k + (p + 1 - i.val)) •
        ρ.toAlternatingMap (snoc₀ (i.removeNth u) z) (f X (u i)) := by
  simp only [coboundaryD, LinearMap.coe_mk, AddHom.coe_mk, MultilinearMap.uncurryRight_apply,
    LinearMap.compMultilinearMap_apply, Fin.init_snoc, Fin.snoc_last, coboundaryDTailLinear_ιMulti]

private theorem coboundaryD_snoc_ιMulti (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (f : AmbientCochain R n L V k) (X : Fin k → ⋀[R]^(n - 1) L) (u : Fin (n - 1) → L) (z : L) :
    coboundaryD ρ k f (snoc₀ X (exteriorPower.ιMulti R (n - 1) u)) z =
      ∑ i : Fin (n - 1), (-1 : R) ^ (k + (n - 1 - i.val)) •
        ρ.toAlternatingMap (FilippovAlgebra.snocRemoveNth i u z) (f X (u i)) := by
  rcases n with _ | _ | p
  · exact (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
  · exact (Finset.sum_eq_zero fun i _ ↦ i.elim0).symm
  · exact coboundaryD_succ_snoc_ιMulti ρ k f X u z

/-- Takhtajan coboundary operator $\partial_\rho : C_{\mathrm{Leib}}^{k+1}(L; V) \to
C_{\mathrm{Leib}}^{k+2}(L; V)$ associated to a Kasymov representation `ρ`. -/
noncomputable def coboundary (ρ : FilippovRepresentation R n L V) (k : ℕ) :
    AmbientCochain R n L V k →ₗ[R] AmbientCochain R n L V (k + 1) :=
  coboundaryA k + coboundaryB k + coboundaryC ρ k + coboundaryD ρ k

/-- Explicit 4-sum Takhtajan formula for `coboundary ρ k f` when the final exterior argument is a
pure wedge `ιMulti R (n - 1) u`. -/
theorem coboundary_snoc_ιMulti (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (f : AmbientCochain R n L V k) (X : Fin k → ⋀[R]^(n - 1) L) (u : Fin (n - 1) → L) (z : L) :
    let Y := Fin.snoc (α := fun _ ↦ ⋀[R]^(n - 1) L) X (exteriorPower.ιMulti R (n - 1) u)
    coboundary ρ k f Y z =
      (∑ j : Fin (k + 1), ∑ r ∈ Finset.univ.filter (j < ·), (-1 : R) ^ (j.val + 1) •
        f (j.removeNth (Function.update Y r (FilippovAlgebra.fundamentalMul R n L (Y j) (Y r)))) z)
      + (∑ j : Fin (k + 1), (-1 : R) ^ (j.val + 1) •
          f (j.removeNth (α := fun _ ↦ ⋀[R]^(n - 1) L) Y)
            (FilippovAlgebra.adExterior R n L (Y j) z))
      + (∑ j : Fin (k + 1), (-1 : R) ^ j.val •
          ρ.exteriorAct (Y j) (f (j.removeNth (α := fun _ ↦ ⋀[R]^(n - 1) L) Y) z))
      + (∑ i : Fin (n - 1), (-1 : R) ^ (k + (n - 1 - i.val)) •
          ρ.toAlternatingMap (FilippovAlgebra.snocRemoveNth i u z) (f X (u i))) := by
  intro Y; change coboundaryA k f Y z + coboundaryB k f Y z +
    coboundaryC ρ k f Y z + coboundaryD ρ k f Y z = _
  rw [coboundaryA_apply, coboundaryB_apply, coboundaryC_apply, coboundaryD_snoc_ιMulti]

private theorem coboundary_zero_singleton (ρ : FilippovRepresentation R n L V)
    (f : AmbientCochain R n L V 0) (W : Fin (0 + 1) → ⋀[R]^(n - 1) L) (z : L) :
    coboundary ρ 0 f W z = -f ![] (FilippovAlgebra.adExterior R n L (W 0) z) +
      ρ.exteriorAct (W 0) (f ![] z) + coboundaryD ρ 0 f W z := by
  change coboundaryA 0 f W z + coboundaryB 0 f W z + coboundaryC ρ 0 f W z + coboundaryD ρ 0 f W z
    = _
  rw [coboundaryA_apply, coboundaryB_apply, coboundaryC_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_zero, zero_add, pow_one,
    neg_one_smul, pow_zero, one_smul]
  have hfilt : (Finset.univ.filter ((0 : Fin (0 + 1)) < ·)) = ∅ := by ext r; simp [Fin.eq_zero r]
  have hrem : rem₀ (0 : Fin (0 + 1)) W = ![] := funext fun i ↦ i.elim0
  rw [hfilt]; simp [hrem]

/-- Degree `1 → 2` formula (`k = 0`) for `coboundary ρ 0 f` on `u : Fin n → L` (`1 ≤ n`). -/
theorem coboundary_zero_apply_ιMulti (hn : 1 ≤ n)
    (ρ : FilippovRepresentation R n L V) (f : AmbientCochain R n L V 0) (u : Fin n → L) :
    coboundary ρ 0 f ![exteriorPower.ιMulti R (n - 1) (initTuple hn u)] (lastElem hn u) =
      -f ![] (FilippovAlgebra.bracket R u) + ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
        ρ.toAlternatingMap (FilippovAlgebra.removeNth i u) (f ![] (u i)) := by
  rcases n with _ | q
  · omega
  · have hsnoc_zero (W : ⋀[R]^q L) : (![W] : Fin 1 → ⋀[R]^q L) = snoc₀ ![] W :=
      funext fun j ↦ by rw [Fin.eq_zero j]; rfl
    simp only [initTuple_succ, lastElem_succ, hsnoc_zero]
    rw [coboundary_zero_singleton (n := q + 1)]
    have hlast : snoc₀ ![] (exteriorPower.ιMulti R (q + 1 - 1) (Fin.init u)) 0 =
      exteriorPower.ιMulti R (q + 1 - 1) (Fin.init u) := rfl
    have had : FilippovAlgebra.adAlternating R (q + 1) L (Fin.init u) (u (Fin.last q)) =
      FilippovAlgebra.bracket R u := congrArg (FilippovAlgebra.bracket R) (Fin.snoc_init_self u)
    rw [hlast, FilippovAlgebra.adExterior_ιMulti, ρ.exteriorAct_ιMulti, had]
    rcases q with _ | p
    · rw [coboundaryD_snoc_ιMulti (n := 1)]
      have h0 : Fin.init u = ![] := funext fun i ↦ i.elim0
      have htail : Fin.tail u = ![] := funext fun i ↦ i.elim0
      simp [h0, htail]
    · change -f ![] (FilippovAlgebra.bracket R u) +
          ρ.toAlternatingMap (Fin.init u) (f ![] (u (Fin.last (p + 1)))) +
          coboundaryD ρ 0 f (snoc₀ ![] (exteriorPower.ιMulti R (p + 1) (Fin.init u)))
            (u (Fin.last (p + 1))) = _
      rw [coboundaryD_succ_snoc_ιMulti, Fin.sum_univ_castSucc (n := p + 1)]
      simp only [FilippovAlgebra.removeNth_succ, Fin.val_castSucc, Fin.val_last,
        Fin.removeNth_last, zero_add, Nat.add_sub_cancel]
      have hcast (i : Fin (p + 1)) :
          snoc₀ (i.removeNth (Fin.init u)) (u (Fin.last (p + 1))) = i.castSucc.removeNth u := by
        conv_rhs => rw [← Fin.snoc_init_self u]
        exact (castSucc_rem₀_snoc₀ i (Fin.init u) (u (Fin.last (p + 1)))).symm
      have hsum : (∑ i : Fin (p + 1), (-1 : R) ^ (p + 1 - i.val) •
            ρ.toAlternatingMap (snoc₀ (i.removeNth (Fin.init u)) (u (Fin.last (p + 1))))
              (f ![] (Fin.init u i))) =
          ∑ i : Fin (p + 1), (-1 : R) ^ (p + 1 - i.val) •
            ρ.toAlternatingMap (i.castSucc.removeNth u) (f ![] (u i.castSucc)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hcast i]; rfl
      rw [Nat.sub_self, pow_zero, one_smul, hsum]; abel

private theorem mapsTo_skewCochain_succ_last {p r : ℕ} [FilippovAlgebra R (p + 2) L]
    (ρ : FilippovRepresentation R (p + 2) L V) {f : AmbientCochain R (p + 2) L V (r + 1)}
    (hf : f ∈ skewCochainSubmodule R (p + 2) L V (r + 1))
    (X : Fin (r + 1) → ⋀[R]^(p + 1) L) (u : Fin (p + 2) → L) (a₀ : Fin (p + 1))
    (hab_last : u a₀.castSucc = u (Fin.last (p + 1))) :
    coboundary ρ (r + 1) f (snoc₀ X (exteriorPower.ιMulti R (p + 1) (Fin.init u)))
      (u (Fin.last (p + 1))) = 0 := by
  let w : Fin (p + 1) → L := Fin.init u
  let z : L := u (Fin.last (p + 1))
  have hwz : w a₀ = z := hab_last
  let ι := exteriorPower.ιMulti R (p + 1) (M := L)
  let Y : Fin (r + 2) → ⋀[R]^(p + 1) L := snoc₀ X (ι w)
  let μ := FilippovAlgebra.fundamentalMul R (p + 2) L
  let ad := FilippovAlgebra.adExterior R (p + 2) L
  change coboundary ρ (r + 1) f (snoc₀ X (exteriorPower.ιMulti R (p + 2 - 1) w)) z = 0
  rw [coboundary_snoc_ιMulti (n := p + 2)]
  change (∑ j : Fin (r + 2), ∑ s ∈ Finset.univ.filter (j < ·),
        (-1 : R) ^ (j.val + 1) • f (rem₀ j (Function.update Y s (μ (Y j) (Y s)))) z) +
      (∑ j : Fin (r + 2), (-1 : R) ^ (j.val + 1) • f (rem₀ j Y) (ad (Y j) z)) +
      (∑ j : Fin (r + 2), (-1 : R) ^ j.val • ρ.exteriorAct (Y j) (f (rem₀ j Y) z)) +
      (∑ i : Fin (p + 1), (-1 : R) ^ (r + 1 + (p + 1 - i.val)) •
        ρ.toAlternatingMap (FilippovAlgebra.snocRemoveNth i w z) (f X (w i))) = 0
  have hA : (∑ j : Fin (r + 2), ∑ s ∈ Finset.univ.filter (j < ·),
        (-1 : R) ^ (j.val + 1) • f (rem₀ j (Function.update Y s (μ (Y j) (Y s)))) z) =
      ∑ j₀ : Fin (r + 1), (-1 : R) ^ (j₀.val + 1) •
        f (snoc₀ (rem₀ j₀ X) (ι (Function.update w a₀ (ad (X j₀) z)))) z := by
    rw [Fin.sum_univ_castSucc]
    have hlast_empty : (Finset.univ.filter (Fin.last (r + 1) < ·)) = ∅ := by
      ext s; simp [not_lt_of_ge (Fin.le_last s)]
    simp only [hlast_empty, Finset.sum_empty, add_zero, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
    rw [Finset.sum_eq_single (Fin.last (r + 1)) (fun s _ hslast ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_lt_last j₀⟩) hnot)]
    · congr 1
      have hrem_last : rem₀ j₀.castSucc (Function.update Y (Fin.last (r + 1))
          (μ (Y j₀.castSucc) (Y (Fin.last (r + 1))))) =
          snoc₀ (rem₀ j₀ X) (μ (X j₀) (exteriorPower.ιMulti R (p + 2 - 1) w)) := by
        simp only [Y, Fin.snoc_castSucc, Fin.snoc_last, Fin.update_snoc_last]
        exact castSucc_rem₀_snoc₀ j₀ X _
      rw [hrem_last]; simp only [μ, FilippovAlgebra.fundamentalMul_apply_ιMulti]
      have hlin (W : ⋀[R]^(p + 1) L) : f (snoc₀ (rem₀ j₀ X) W) z = (f.curryRight _ W) z := rfl
      rw [hlin, map_sum, LinearMap.sum_apply]; simp only [← hlin]
      change (∑ i : Fin (p + 1),
        f (snoc₀ (rem₀ j₀ X) (ι (Function.update w i (ad (X j₀) (w i))))) z) = _
      rw [Finset.sum_eq_single a₀ (fun i _ hia₀ ↦ ?_) (fun h ↦ absurd (Finset.mem_univ a₀) h)]
      · rw [hwz]
      · let u' : Fin (p + 2) → L := snoc₀ (Function.update w i (ad (X j₀) (w i))) z
        have hu' : u' a₀.castSucc = u' (Fin.last (p + 1)) := by
          dsimp only [u', snoc₀]; rw [Fin.snoc_castSucc, Fin.snoc_last,
            Function.update_of_ne hia₀.symm, hwz]
        have hf0 := hf (rem₀ j₀ X) u' a₀.castSucc (Fin.last (p + 1)) hu'
          (Fin.castSucc_lt_last a₀).ne
        simp only [initTuple_succ, lastElem_succ, u', snoc₀, Fin.init_snoc, Fin.snoc_last] at hf0
        exact hf0
    · obtain ⟨s₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hslast
      have hupd : Function.update Y s₀.castSucc (μ (Y j₀.castSucc) (Y s₀.castSucc)) =
          snoc₀ (Function.update X s₀ (μ (X j₀) (X s₀))) (ι w) := by
        simp only [Y, Fin.snoc_castSucc, snoc₀_update_castSucc]
      rw [hupd, castSucc_rem₀_snoc₀]
      have hf0 : f (snoc₀ (rem₀ j₀ (Function.update X s₀ (μ (X j₀) (X s₀)))) (ι w)) z = 0 :=
        hf _ u a₀.castSucc (Fin.last (p + 1)) hab_last (Fin.castSucc_lt_last a₀).ne
      rw [hf0, smul_zero]
  have hB : (∑ j : Fin (r + 2), (-1 : R) ^ (j.val + 1) • f (rem₀ j Y) (ad (Y j) z)) =
      ∑ j₀ : Fin (r + 1), (-1 : R) ^ (j₀.val + 1) • f (snoc₀ (rem₀ j₀ X) (ι w)) (ad (X j₀) z) := by
    rw [Fin.sum_univ_castSucc]
    have hlast_zero : f (rem₀ (Fin.last (r + 1)) Y) (ad (Y (Fin.last (r + 1))) z) = 0 := by
      have had_last : ad (Y (Fin.last (r + 1))) z = FilippovAlgebra.bracket R u := by
        rw [show Y (Fin.last (r + 1)) = exteriorPower.ιMulti R (p + 2 - 1) w by simp [Y, ι]]
        simp only [ad, FilippovAlgebra.adExterior_ιMulti]
        exact congrArg (FilippovAlgebra.bracket R) (Fin.snoc_init_self u)
      rw [had_last, (FilippovAlgebra.bracket R).map_eq_zero_of_eq u hab_last
        (Fin.castSucc_lt_last a₀).ne, map_zero]
    rw [hlast_zero, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun j₀ _ ↦ by
      simp only [Fin.val_castSucc, Y, Fin.snoc_castSucc, castSucc_rem₀_snoc₀]
  have hAB : (∑ j₀ : Fin (r + 1), (-1 : R) ^ (j₀.val + 1) •
        f (snoc₀ (rem₀ j₀ X) (ι (Function.update w a₀ (ad (X j₀) z)))) z) +
      (∑ j₀ : Fin (r + 1), (-1 : R) ^ (j₀.val + 1) •
        f (snoc₀ (rem₀ j₀ X) (ι w)) (ad (X j₀) z)) = 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j₀ _ ↦ ?_; rw [← smul_add]
    let f' : SkewCochain R (p + 2) L V (r + 1) := ⟨f, hf⟩
    let g := skewToAlternatingSucc R L V f' (rem₀ j₀ X)
    let v₁ : Fin (p + 2) → L := snoc₀ (Function.update w a₀ (ad (X j₀) z)) z
    let v₂ : Fin (p + 2) → L := snoc₀ w (ad (X j₀) z)
    have hv_swap : v₂ = v₁ ∘ Equiv.swap a₀.castSucc (Fin.last (p + 1)) := by
      ext t; refine Fin.lastCases (by simp [v₁, v₂, Equiv.swap_apply_right]) (fun c ↦ ?_) t
      rcases eq_or_ne c a₀ with rfl | hca₀
      · simp [v₁, v₂, Equiv.swap_apply_left, hwz, (Fin.castSucc_lt_last c).ne.symm]
      · simp [v₁, v₂, Equiv.swap_apply_of_ne_of_ne
          ((Fin.castSucc_injective (p + 1)).ne hca₀) (Fin.castSucc_lt_last c).ne,
          (Fin.castSucc_injective (p + 1)).ne hca₀]
    have hg_sum : g v₁ + g v₂ = 0 := by
      rw [hv_swap]; exact g.map_add_swap v₁ (Fin.castSucc_lt_last a₀).ne
    have hg₁ : g v₁ = f (snoc₀ (rem₀ j₀ X) (ι (Function.update w a₀ (ad (X j₀) z)))) z := by
      change skewToAlternatingSucc R L V f' (rem₀ j₀ X) v₁ = _
      rw [skewToAlternatingSucc_apply]; simp only [f', v₁, ι, Fin.init_snoc, Fin.snoc_last]
    have hg₂ : g v₂ = f (snoc₀ (rem₀ j₀ X) (ι w)) (ad (X j₀) z) := by
      change skewToAlternatingSucc R L V f' (rem₀ j₀ X) v₂ = _
      rw [skewToAlternatingSucc_apply]; simp only [f', v₂, ι, Fin.init_snoc, Fin.snoc_last]
    rw [← hg₁, ← hg₂, hg_sum, smul_zero]
  have hC : (∑ j : Fin (r + 2), (-1 : R) ^ j.val • ρ.exteriorAct (Y j) (f (rem₀ j Y) z)) =
      (-1 : R) ^ (r + 1) • ρ.toAlternatingMap w (f X z) := by
    rw [Fin.sum_univ_castSucc]
    have hinit_zero : (∑ j₀ : Fin (r + 1), (-1 : R) ^ j₀.castSucc.val •
        ρ.exteriorAct (Y j₀.castSucc) (f (rem₀ j₀.castSucc Y) z)) = 0 := by
      refine Finset.sum_eq_zero fun j₀ _ ↦ ?_
      have hf0 : f (snoc₀ (rem₀ j₀ X) (ι w)) z = 0 :=
        hf (rem₀ j₀ X) u a₀.castSucc (Fin.last (p + 1)) hab_last (Fin.castSucc_lt_last a₀).ne
      simp only [Y, castSucc_rem₀_snoc₀, hf0, map_zero, smul_zero]
    rw [hinit_zero, zero_add,
      show Y (Fin.last (r + 1)) = exteriorPower.ιMulti R (p + 2 - 1) w by simp [Y, ι],
      show rem₀ (Fin.last (r + 1)) Y = X by simp [Y], Fin.val_last, ρ.exteriorAct_ιMulti]
  have hD : (∑ i : Fin (p + 1), (-1 : R) ^ (r + 1 + (p + 1 - i.val)) •
        ρ.toAlternatingMap (FilippovAlgebra.snocRemoveNth i w z) (f X (w i))) =
      -((-1 : R) ^ (r + 1) • ρ.toAlternatingMap w (f X z)) := by
    rw [Fintype.sum_eq_single a₀ (fun i hia₀ ↦ ?_)]
    · change (-1 : R) ^ (r + 1 + (p + 1 - a₀.val)) •
        ρ.toAlternatingMap (Fin.snoc (a₀.removeNth w) z) (f X (w a₀)) = _
      rw [← hwz, ρ.toAlternatingMap.map_snoc_removeNth a₀ w (w a₀), Function.update_eq_self,
        LinearMap.smul_apply, smul_smul, ← pow_add]
      have hexp : r + 1 + (p + 1 - a₀.val) + (p - a₀.val) = 2 * (p - a₀.val) + (r + 1) + 1 := by
        omega
      rw [hexp, pow_add, pow_one, mul_neg_one, neg_smul, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul]
    · obtain ⟨q₀, hq₀⟩ := Fin.exists_succAbove_eq hia₀.symm
      have hrep : snoc₀ (i.removeNth w) z q₀.castSucc = snoc₀ (i.removeNth w) z (Fin.last p) := by
        simp [Fin.removeNth, hq₀, hwz]
      have hzero_ρ : ρ.toAlternatingMap (FilippovAlgebra.snocRemoveNth i w z) = 0 :=
        ρ.toAlternatingMap.map_eq_zero_of_eq (snoc₀ (i.removeNth w) z) hrep
          (Fin.castSucc_lt_last q₀).ne
      rw [hzero_ρ, LinearMap.zero_apply, smul_zero]
  rw [hA, hB, hAB, zero_add, hC, hD, add_neg_cancel]

/-- The Takhtajan coboundary `coboundary ρ k` preserves the skew-symmetric $n$-Lie cochain
submodule: $\partial_\rho(C^{k+1}(L; V)) \subseteq C^{k+2}(L; V)$. -/
theorem mapsTo_skewCochain (ρ : FilippovRepresentation R n L V) (k : ℕ)
    {f : AmbientCochain R n L V k} (hf : f ∈ skewCochainSubmodule R n L V k) :
    coboundary ρ k f ∈ skewCochainSubmodule R n L V (k + 1) := by
  intro X u a b hab hne; rcases n with _ | _ | p
  · exact a.elim0
  · exact absurd (Fin.ext (by omega : a.val = b.val)) hne
  · simp only [initTuple_succ, lastElem_succ]
    have hwlog : ∀ a' b' : Fin (p + 2), a' < b' → u a' = u b' →
        coboundary ρ k f (snoc₀ X (exteriorPower.ιMulti R (p + 1) (Fin.init u)))
          (u (Fin.last (p + 1))) = 0 := by
      intro a' b' hlt hab'; rcases k with _ | r
      · have hX : snoc₀ X (exteriorPower.ιMulti R (p + 1) (Fin.init u)) =
            ![exteriorPower.ιMulti R (p + 1) (Fin.init u)] :=
          funext fun j ↦ by rw [Fin.eq_zero j]; rfl
        rw [hX]
        have hzero := coboundary_zero_apply_ιMulti (n := p + 2) (by omega) ρ f u
        simp only [initTuple_succ, lastElem_succ] at hzero
        change coboundary ρ 0 f ![exteriorPower.ιMulti R (p + 2 - 1) (Fin.init u)]
          (u (Fin.last (p + 1))) = 0
        rw [hzero, (FilippovAlgebra.bracket R).map_eq_zero_of_eq u hab' hlt.ne,
          map_zero, neg_zero, zero_add]
        let g₀ : L →ₗ[R] L [⋀^Fin (p + 1)]→ₗ[R] V :=
          { toFun := fun y ↦ (LinearMap.applyₗ (f ![] y)).compAlternatingMap ρ.toAlternatingMap
            map_add' := fun _ _ ↦ by ext; simp [map_add]
            map_smul' := fun _ _ ↦ by ext; simp [map_smul] }
        have hsum : (∑ i : Fin (p + 2), (-1 : R) ^ (p + 2 - 1 - i.val) •
              ρ.toAlternatingMap (FilippovAlgebra.removeNth i u) (f ![] (u i))) =
            (-1 : R) ^ (p + 1) • AlternatingMap.alternatizeUncurryFin g₀ u := by
          rw [AlternatingMap.alternatizeUncurryFin_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (-1 : R) ^ (p + 1 - i.val) • ρ.toAlternatingMap (i.removeNth u) (f ![] (u i)) =
            (-1 : R) ^ (p + 1) • ((-1 : ℤ) ^ (i : ℕ) •
              ρ.toAlternatingMap (i.removeNth u) (f ![] (u i)))
          rw [← Int.cast_smul_eq_zsmul R]; push_cast; rw [smul_smul, ← pow_add]
          have hexp : p + 1 + i.val = 2 * i.val + (p + 1 - i.val) := by omega
          rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
        rw [hsum, (AlternatingMap.alternatizeUncurryFin g₀).map_eq_zero_of_eq u hab' hlt.ne,
          smul_zero]
      · refine Fin.lastCases (fun hlt_last hab_last ↦ ?_) (fun b₀ hlt₀ hab₀ ↦ ?_) b' hlt hab'
        · obtain ⟨a₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hlt_last.ne
          exact mapsTo_skewCochain_succ_last ρ hf X u a₀ hab_last
        · obtain ⟨a₀, rfl⟩ := Fin.exists_castSucc_eq.mpr
            (lt_trans hlt₀ (Fin.castSucc_lt_last b₀)).ne
          have hw0 : exteriorPower.ιMulti R (p + 1) (Fin.init u) = 0 :=
            (exteriorPower.ιMulti R (p + 1)).map_eq_zero_of_eq (Fin.init u) hab₀
              (Fin.castSucc_lt_castSucc_iff.mp hlt₀).ne
          rw [(coboundary ρ (r + 1) f).map_coord_zero (Fin.last (r + 1)) (by simp [hw0]),
            LinearMap.zero_apply]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hwlog a b hlt hab
    · exact hwlog b a hgt hab.symm

/-- Restricted Takhtajan coboundary operator $\partial_\rho : C^{k+1}(L; V) \to C^{k+2}(L; V)$ on
skew-symmetric $n$-Lie cochains. -/
noncomputable def skewCoboundary (ρ : FilippovRepresentation R n L V) (k : ℕ) :
    SkewCochain R n L V k →ₗ[R] SkewCochain R n L V (k + 1) where
  toFun f := ⟨coboundary ρ k f.val, mapsTo_skewCochain ρ k f.property⟩
  map_add' f₁ f₂ := Subtype.ext <| map_add (coboundary ρ k) f₁.val f₂.val
  map_smul' c f := Subtype.ext <| map_smul (coboundary ρ k) c f.val

@[simp, grind =]
theorem coe_skewCoboundary (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (f : SkewCochain R n L V k) : (skewCoboundary ρ k f).val = coboundary ρ k f.val := by rfl

end Coboundary

/-! ### 3. Cartan Calculus and $\partial_\rho \circ \partial_\rho = 0$ -/

section CartanCalculus
variable {R : Type*} {n : ℕ} {L V : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] [AddCommGroup V] [Module R V]

/-- Lie derivative $\mathcal{L}_{\mathfrak{X}} : C_{\mathrm{Leib}}^{k+1}(L; V) \to
C_{\mathrm{Leib}}^{k+1}(L; V)$ along `X : ⋀[R]^(n - 1) L`. -/
noncomputable def lieDerivative (ρ : FilippovRepresentation R n L V) (k : ℕ) (X : ⋀[R]^(n - 1) L) :
    AmbientCochain R n L V k →ₗ[R] AmbientCochain R n L V k where
  toFun f := (postcompEnd (ρ.exteriorAct X)).compMultilinearMap f -
    (∑ r : Fin k, f.compLinearMap
      (Function.update (fun _ : Fin k ↦ LinearMap.id) r (FilippovAlgebra.fundamentalMul R n L X))) -
    (precompEnd (FilippovAlgebra.adExterior R n L X)).compMultilinearMap f
  map_add' _ _ := MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.sum_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, postcompEnd, precompEnd, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, map_add, Finset.sum_add_distrib]; abel
  map_smul' _ _ := MultilinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp [postcompEnd, precompEnd, Finset.smul_sum, smul_sub]

@[simp, grind =]
theorem lieDerivative_apply (ρ : FilippovRepresentation R n L V) (k : ℕ) (X : ⋀[R]^(n - 1) L)
    (f : AmbientCochain R n L V k) (Y : Fin k → ⋀[R]^(n - 1) L) (z : L) :
    lieDerivative ρ k X f Y z = ρ.exteriorAct X (f Y z) -
      (∑ r : Fin k, f (Function.update Y r (FilippovAlgebra.fundamentalMul R n L X (Y r))) z) -
      f Y (FilippovAlgebra.adExterior R n L X z) := by
  simp only [lieDerivative, LinearMap.coe_mk, AddHom.coe_mk, sub_apply, FunLike.coe_sum,
    Finset.sum_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, postcompEnd, precompEnd, LinearMap.comp_apply]
  congr 2; refine Finset.sum_congr rfl fun r _ ↦ congrArg (f · z) (funext fun q ↦ ?_)
  rcases eq_or_ne q r with rfl | hqr <;> simp [*]

private noncomputable def lieDerivativeLinear (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (f : AmbientCochain R n L V k) : ⋀[R]^(n - 1) L →ₗ[R] AmbientCochain R n L V k where
  toFun X := lieDerivative ρ k X f
  map_add' X₁ X₂ := MultilinearMap.ext fun Y ↦ LinearMap.ext fun z ↦ by
    simp only [add_apply, LinearMap.add_apply, lieDerivative_apply, map_add, f.map_update_add,
      Finset.sum_add_distrib]; abel
  map_smul' c X := MultilinearMap.ext fun Y ↦ LinearMap.ext fun z ↦ by
    simp [lieDerivative_apply, map_smul, f.map_update_smul, Finset.smul_sum, smul_sub]

/-- Cartan's magic formula on ambient Takhtajan cochains:
$\iota_{\mathfrak{X}} \circ \partial_\rho + \partial_\rho \circ \iota_{\mathfrak{X}} =
\mathcal{L}_{\mathfrak{X}}$. -/
theorem contraction_coboundary_add_coboundary_contraction
    (ρ : FilippovRepresentation R n L V) (k : ℕ) (X : ⋀[R]^(n - 1) L)
    (f : AmbientCochain R n L V (k + 1)) :
    contraction (k + 1) X (coboundary ρ (k + 1) f) + coboundary ρ k (contraction k X f) =
      lieDerivative ρ (k + 1) X f := by
  refine MultilinearMap.ext fun Y ↦ LinearMap.ext fun z ↦ ?_
  simp only [add_apply, LinearMap.add_apply, contraction_apply, lieDerivative_apply]
  let W : Fin (k + 2) → ⋀[R]^(n - 1) L := cons₀ X Y
  let μ := FilippovAlgebra.fundamentalMul R n L
  have hrem0 : rem₀ (0 : Fin (k + 2)) W = Y := by ext t; simp [W]
  have hrem_succ (j : Fin (k + 1)) : rem₀ j.succ W = cons₀ X (rem₀ j Y) := by
    ext t; cases t using Fin.cases <;> simp [W, Fin.removeNth]
  have hA : coboundaryA (k + 1) f W z + coboundaryA k (contraction k X f) Y z =
      -∑ r : Fin (k + 1), f (Function.update Y r (μ X (Y r))) z := by
    rw [coboundaryA_apply, coboundaryA_apply, Fin.sum_univ_succ]
    have h0 : (∑ s ∈ Finset.univ.filter ((0 : Fin (k + 2)) < ·),
        (-1 : R) ^ ((0 : Fin (k + 2)).val + 1) •
          f (rem₀ 0 (Function.update W s (μ (W 0) (W s)))) z) =
        -∑ r : Fin (k + 1), f (Function.update Y r (μ X (Y r))) z := by
      rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_bij (fun (r : Fin (k + 1)) _ ↦ r.succ) (fun _ _ ↦ by simp [Fin.succ_pos])
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h) ?_ ?_).symm
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hs.ne'; exact ⟨r, Finset.mem_univ _, rfl⟩
      · intro r _; simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, W, Fin.cons_zero,
          Fin.cons_succ]
        refine congrArg (-f · z) (funext fun t ↦ ?_)
        rcases eq_or_ne t r with rfl | htr <;> simp [*]
    have hsucc : (∑ j : Fin (k + 1), ∑ s ∈ Finset.univ.filter (j.succ < ·),
          (-1 : R) ^ (j.succ.val + 1) •
            f (rem₀ j.succ (Function.update W s (μ (W j.succ) (W s)))) z) =
        -∑ j : Fin (k + 1), ∑ r ∈ Finset.univ.filter (j < ·),
          (-1 : R) ^ (j.val + 1) •
            f (cons₀ X (rem₀ j (Function.update Y r (μ (Y j) (Y r))))) z := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine (Finset.sum_bij (fun r _ ↦ r.succ) ?_
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h) ?_ ?_).symm
      · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact Fin.succ_lt_succ_iff.mpr hr
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero (lt_trans (Fin.succ_pos j) hs).ne'
        exact ⟨r, by simp [Fin.succ_lt_succ_iff.mp hs], rfl⟩
      · intro r _
        have hexp : (-1 : R) ^ (j.succ.val + 1) = -((-1 : R) ^ (j.val + 1)) := by
          simp [Fin.val_succ, pow_succ]
        rw [hexp, neg_smul]; refine congrArg (-((-1 : R) ^ (j.val + 1) • f · z)) (funext fun t ↦ ?_)
        cases t using Fin.cases with
        | zero => simp [W, Fin.removeNth, (Fin.succ_ne_zero r).symm]
        | succ q =>
          simp only [Fin.removeNth, Fin.succ_succAbove_succ, Fin.cons_succ]
          rcases eq_or_ne (j.succAbove q) r with hqr | hqr <;>
            simp [W, hqr, (Fin.succ_injective _).ne]
    rw [h0, hsucc]; simp only [contraction_apply]; abel
  have hB : coboundaryB (k + 1) f W z + coboundaryB k (contraction k X f) Y z =
      -f Y (FilippovAlgebra.adExterior R n L X z) := by
    rw [coboundaryB_apply, coboundaryB_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, W, Fin.cons_zero, hrem0,
      Fin.cons_succ, hrem_succ, contraction_apply]
    have hcancel : (∑ j : Fin (k + 1), (-1 : R) ^ (j.succ.val + 1) •
        f (cons₀ X (rem₀ j Y)) (FilippovAlgebra.adExterior R n L (Y j) z)) =
        -∑ j : Fin (k + 1), (-1 : R) ^ (j.val + 1) •
          f (cons₀ X (rem₀ j Y)) (FilippovAlgebra.adExterior R n L (Y j) z) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_succ, pow_succ, neg_smul]
    rw [hcancel]; abel
  have hC : coboundaryC ρ (k + 1) f W z + coboundaryC ρ k (contraction k X f) Y z =
      ρ.exteriorAct X (f Y z) := by
    rw [coboundaryC_apply, coboundaryC_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, W, Fin.cons_zero, hrem0, Fin.cons_succ,
      hrem_succ, contraction_apply]
    have hcancel : (∑ j : Fin (k + 1), (-1 : R) ^ j.succ.val •
        ρ.exteriorAct (Y j) (f (cons₀ X (rem₀ j Y)) z)) =
        -∑ j : Fin (k + 1), (-1 : R) ^ j.val • ρ.exteriorAct (Y j) (f (cons₀ X (rem₀ j Y)) z) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.val_succ, pow_succ, neg_smul]
    rw [hcancel]; abel
  have hD : coboundaryD ρ (k + 1) f W z + coboundaryD ρ k (contraction k X f) Y z = 0 := by
    rcases n with _ | _ | p
    · simp [coboundaryD]
    · simp [coboundaryD]
    · have hinitW : Fin.init W = cons₀ X (Fin.init Y) := by
        ext t; cases t using Fin.cases <;> simp [W, Fin.init]
      have hlastW : W (Fin.last (k + 1)) = Y (Fin.last k) := by
        change cons₀ X Y (Fin.last k).succ = Y (Fin.last k); simp
      change coboundaryDTailLinear ρ (k + 1) (f (Fin.init W)) (W (Fin.last (k + 1))) z +
        coboundaryDTailLinear ρ k (f (cons₀ X (Fin.init Y))) (Y (Fin.last k)) z = 0
      rw [hinitW, hlastW]
      have hneg : coboundaryDTailLinear ρ (k + 1) (f (cons₀ X (Fin.init Y))) =
          -coboundaryDTailLinear ρ k (f (cons₀ X (Fin.init Y))) := by
        refine exteriorPower.linearMap_ext (AlternatingMap.ext fun u ↦ LinearMap.ext fun z' ↦ ?_)
        simp only [LinearMap.compAlternatingMap_apply, LinearMap.neg_apply,
          coboundaryDTailLinear_ιMulti, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hexp : (-1 : R) ^ (k + 1 + (p + 1 - i.val)) = -((-1 : R) ^ (k + (p + 1 - i.val))) := by
          rw [show k + 1 + (p + 1 - i.val) = (k + (p + 1 - i.val)) + 1 by omega, pow_succ,
            mul_neg_one]
        rw [hexp, neg_smul]
      rw [hneg, LinearMap.neg_apply, LinearMap.neg_apply, neg_add_cancel]
  simp only [coboundary, LinearMap.add_apply, add_apply]
  calc
    (coboundaryA (k + 1) f W z + coboundaryB (k + 1) f W z +
        coboundaryC ρ (k + 1) f W z + coboundaryD ρ (k + 1) f W z) +
      (coboundaryA k (contraction k X f) Y z + coboundaryB k (contraction k X f) Y z +
        coboundaryC ρ k (contraction k X f) Y z + coboundaryD ρ k (contraction k X f) Y z)
      = (coboundaryC ρ (k + 1) f W z + coboundaryC ρ k (contraction k X f) Y z) +
          (coboundaryA (k + 1) f W z + coboundaryA k (contraction k X f) Y z) +
          (coboundaryB (k + 1) f W z + coboundaryB k (contraction k X f) Y z) +
          (coboundaryD ρ (k + 1) f W z + coboundaryD ρ k (contraction k X f) Y z) := by abel
    _ = _ := by rw [hC, hA, hB, hD, add_zero]; abel

private theorem lieDerivative_coboundaryA_comm (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (Y₀ : ⋀[R]^(n - 1) L) (f : AmbientCochain R n L V k) :
    lieDerivative ρ (k + 1) Y₀ (coboundaryA k f) = coboundaryA k (lieDerivative ρ k Y₀ f) := by
  rcases k with _ | k₀
  · refine MultilinearMap.ext fun X ↦ LinearMap.ext fun z ↦ ?_
    have hfilt (j : Fin 1) : (Finset.univ.filter (j < ·)) = ∅ := by
      ext r; simp [Fin.eq_zero j, Fin.eq_zero r]
    simp only [lieDerivative_apply, coboundaryA_apply, hfilt]; simp
  · refine MultilinearMap.ext fun X ↦ LinearMap.ext fun z ↦ ?_
    let μ := FilippovAlgebra.fundamentalMul R n L
    simp only [lieDerivative_apply, coboundaryA_apply, map_sum, map_smul, Finset.sum_sub_distrib,
      smul_sub]
    congr 2; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨s₀, rfl⟩ := Fin.exists_succAbove_eq hs.ne.symm
    rw [← Finset.smul_sum]; congr 1
    let W := rem₀ j (Function.update X (j.succAbove s₀) (μ (X j) (X (j.succAbove s₀))))
    have hW : W = Function.update (rem₀ j X) s₀ (μ (X j) (X (j.succAbove s₀))) :=
      rem₀_update_succAbove j s₀ X _
    change (∑ r : Fin (k₀ + 2), _) = ∑ t : Fin (k₀ + 1), f (Function.update W t (μ Y₀ (W t))) z
    rw [Fin.sum_univ_succAbove _ j, Fin.sum_univ_succAbove _ s₀, Fin.sum_univ_succAbove _ s₀]
    have hrj : f (rem₀ j (Function.update (Function.update X j (μ Y₀ (X j))) (j.succAbove s₀)
        (μ (Function.update X j (μ Y₀ (X j)) j)
          (Function.update X j (μ Y₀ (X j)) (j.succAbove s₀))))) z =
        f (Function.update W s₀ (μ (μ Y₀ (X j)) (X (j.succAbove s₀)))) z := by
      refine congrArg (f · z) (funext fun q ↦ ?_); rcases eq_or_ne q s₀ with hq | hq
      · subst q; simp [Fin.succAbove_ne]
      · simp [W, hW, Fin.removeNth, hq, Fin.succAbove_ne]
    have hrs : f (rem₀ j (Function.update
        (Function.update X (j.succAbove s₀) (μ Y₀ (X (j.succAbove s₀)))) (j.succAbove s₀)
        (μ (Function.update X (j.succAbove s₀) (μ Y₀ (X (j.succAbove s₀))) j)
          (Function.update X (j.succAbove s₀) (μ Y₀ (X (j.succAbove s₀))) (j.succAbove s₀))))) z =
        f (Function.update W s₀ (μ (X j) (μ Y₀ (X (j.succAbove s₀))))) z := by
      refine congrArg (f · z) (funext fun q ↦ ?_); rcases eq_or_ne q s₀ with hq | hq
      · subst q; simp [(Fin.succAbove_ne j s₀).symm]
      · simp [W, hW, Fin.removeNth, hq]
    have hrest : (∑ u₀ : Fin k₀, f (rem₀ j (Function.update
        (Function.update X (j.succAbove (s₀.succAbove u₀))
          (μ Y₀ (X (j.succAbove (s₀.succAbove u₀))))) (j.succAbove s₀)
        (μ (Function.update X (j.succAbove (s₀.succAbove u₀))
            (μ Y₀ (X (j.succAbove (s₀.succAbove u₀)))) j)
          (Function.update X (j.succAbove (s₀.succAbove u₀))
            (μ Y₀ (X (j.succAbove (s₀.succAbove u₀)))) (j.succAbove s₀))))) z) =
        ∑ u₀ : Fin k₀, f (Function.update W (s₀.succAbove u₀) (μ Y₀ (W (s₀.succAbove u₀)))) z := by
      refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
      have hne_s : j.succAbove (s₀.succAbove u₀) ≠ j.succAbove s₀ :=
        (Fin.succAbove_right_injective).ne (Fin.succAbove_ne s₀ u₀)
      have hne_j : j ≠ j.succAbove (s₀.succAbove u₀) := (Fin.succAbove_ne _ _).symm
      refine congrArg (f · z) (funext fun q ↦ ?_); rcases eq_or_ne q s₀ with hqs | hqs
      · subst q; simp [W, hW, Fin.removeNth, hne_j, hne_s.symm, (Fin.succAbove_ne s₀ u₀).symm]
      · rcases eq_or_ne q (s₀.succAbove u₀) with hqu | hqu
        · subst q; simp [W, hW, Fin.removeNth, hqs]
        · simp [W, hW, Fin.removeNth, hqs, hqu]
    have hWs₀ : W s₀ = μ (X j) (X (j.succAbove s₀)) := by simp [hW]
    rw [hrj, hrs, hrest, ← add_assoc, ← LinearMap.add_apply, ← f.map_update_add, hWs₀,
      ← FilippovAlgebra.fundamentalMul_leibniz]

private theorem lieDerivative_coboundaryB_comm (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (Y₀ : ⋀[R]^(n - 1) L) (f : AmbientCochain R n L V k) :
    lieDerivative ρ (k + 1) Y₀ (coboundaryB k f) = coboundaryB k (lieDerivative ρ k Y₀ f) := by
  refine MultilinearMap.ext fun X ↦ LinearMap.ext fun z ↦ ?_
  let μ := FilippovAlgebra.fundamentalMul R n L
  let ad := FilippovAlgebra.adExterior R n L
  simp only [lieDerivative_apply, coboundaryB_apply, map_sum, map_smul, Finset.sum_sub_distrib,
    smul_sub]; rw [Finset.sum_comm (f := fun r j ↦ _)]
  have hmid : (∑ j : Fin (k + 1), ∑ r : Fin (k + 1), (-1 : R) ^ (j.val + 1) •
      f (rem₀ j (Function.update X r (μ Y₀ (X r)))) (ad (Function.update X r (μ Y₀ (X r)) j) z)) =
      (∑ j : Fin (k + 1), (-1 : R) ^ (j.val + 1) • f (rem₀ j X) (ad (μ Y₀ (X j)) z)) +
      (∑ j : Fin (k + 1), (-1 : R) ^ (j.val + 1) •
        ∑ t : Fin k, f (Function.update (rem₀ j X) t (μ Y₀ (rem₀ j X t))) (ad (X j) z)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, ← Finset.smul_sum, Fin.sum_univ_succAbove _ j]; congr 1
    have hdiag : rem₀ j (Function.update X j (μ Y₀ (X j))) = rem₀ j X := by
      ext q; simp [Fin.removeNth]
    rw [hdiag, Function.update_self]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Function.update_of_ne (Fin.succAbove_ne j t).symm,
      rem₀_update_succAbove j t X (μ Y₀ (X (j.succAbove t)))]; rfl
  rw [hmid]; apply sub_eq_zero.mp
  have had (j : Fin (k + 1)) : f (rem₀ j X) (ad (μ Y₀ (X j)) z) =
      f (rem₀ j X) (ad Y₀ (ad (X j) z)) - f (rem₀ j X) (ad (X j) (ad Y₀ z)) := by
    have hcomm := congr($(FilippovAlgebra.adExterior_fundamentalMul R n L Y₀ (X j)) z)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hcomm
    rw [show ad (μ Y₀ (X j)) z = _ from hcomm, map_sub]
  simp_rw [had, smul_sub, Finset.sum_sub_distrib]; abel

private theorem lieDerivative_coboundaryC_comm (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (Y₀ : ⋀[R]^(n - 1) L) (f : AmbientCochain R n L V k) :
    lieDerivative ρ (k + 1) Y₀ (coboundaryC ρ k f) = coboundaryC ρ k (lieDerivative ρ k Y₀ f) := by
  refine MultilinearMap.ext fun X ↦ LinearMap.ext fun z ↦ ?_
  let μ := FilippovAlgebra.fundamentalMul R n L
  simp only [lieDerivative_apply, coboundaryC_apply, map_sum, map_smul, map_sub,
    Finset.sum_sub_distrib, smul_sub]; rw [Finset.sum_comm (f := fun r j ↦ _)]
  have hmid : (∑ j : Fin (k + 1), ∑ r : Fin (k + 1), (-1 : R) ^ j.val •
      ρ.exteriorAct (Function.update X r (μ Y₀ (X r)) j)
        (f (rem₀ j (Function.update X r (μ Y₀ (X r)))) z)) =
      (∑ j : Fin (k + 1), (-1 : R) ^ j.val • ρ.exteriorAct (μ Y₀ (X j)) (f (rem₀ j X) z)) +
      (∑ j : Fin (k + 1), (-1 : R) ^ j.val • ∑ t : Fin k, ρ.exteriorAct (X j)
        (f (Function.update (rem₀ j X) t (μ Y₀ (rem₀ j X t))) z)) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, ← Finset.smul_sum, Fin.sum_univ_succAbove _ j]; congr 1
    have hdiag : rem₀ j (Function.update X j (μ Y₀ (X j))) = rem₀ j X := by
      ext q; simp [Fin.removeNth]
    rw [hdiag, Function.update_self]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Function.update_of_ne (Fin.succAbove_ne j t).symm,
      rem₀_update_succAbove j t X (μ Y₀ (X (j.succAbove t)))]; rfl
  rw [hmid]; apply sub_eq_zero.mp
  have hρ (j : Fin (k + 1)) : ρ.exteriorAct (μ Y₀ (X j)) (f (rem₀ j X) z) =
      ρ.exteriorAct Y₀ (ρ.exteriorAct (X j) (f (rem₀ j X) z)) -
        ρ.exteriorAct (X j) (ρ.exteriorAct Y₀ (f (rem₀ j X) z)) := by
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply] using
      (congr($(ρ.exteriorAct_commutator Y₀ (X j)) (f (rem₀ j X) z))).symm
  simp_rw [hρ, smul_sub, Finset.sum_sub_distrib]; abel

private theorem lieDerivative_coboundaryD_comm (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (Y₀ : ⋀[R]^(n - 1) L) (f : AmbientCochain R n L V k) :
    lieDerivative ρ (k + 1) Y₀ (coboundaryD ρ k f) = coboundaryD ρ k (lieDerivative ρ k Y₀ f) := by
  rcases n with _ | _ | p
  · simp [coboundaryD]
  · simp [coboundaryD]
  · let Φ : ⋀[R]^(p + 1) L →ₗ[R] AmbientCochain R (p + 2) L V (k + 1) :=
      lieDerivativeLinear ρ (k + 1) (coboundaryD ρ k f) -
        (coboundaryD ρ k).comp (lieDerivativeLinear ρ k f)
    suffices hΦ : Φ = 0 from sub_eq_zero.mp congr($hΦ Y₀)
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun y ↦ ?_)
    refine ambientCochain_succ_ext_ιMulti fun X' u z ↦ ?_
    let Yy : ⋀[R]^(p + 2 - 1) L := exteriorPower.ιMulti R (p + 2 - 1) y
    let Xu : Fin (k + 1) → ⋀[R]^(p + 1) L := snoc₀ X' (exteriorPower.ιMulti R (p + 1) u)
    let μ := FilippovAlgebra.fundamentalMul R (p + 2) L
    let ady := FilippovAlgebra.adAlternating R (p + 2) L y
    change lieDerivative ρ (k + 1) Yy (coboundaryD ρ k f) Xu z -
      coboundaryD ρ k (lieDerivative ρ k Yy f) Xu z = 0
    rw [lieDerivative_apply]
    simp only [Xu, coboundaryD_succ_snoc_ιMulti, Yy, ρ.exteriorAct_ιMulti,
      FilippovAlgebra.adExterior_ιMulti, map_sum, map_smul, lieDerivative_apply,
      Fin.sum_univ_castSucc (n := k)]
    have hcast_sum : (∑ r : Fin k, coboundaryD ρ k f
          (Function.update (snoc₀ X' (exteriorPower.ιMulti R (p + 1) u)) r.castSucc
            (μ Yy (snoc₀ X' (exteriorPower.ιMulti R (p + 1) u) r.castSucc))) z) =
        ∑ i : Fin (p + 1), (-1 : R) ^ (k + (p + 1 - i.val)) • ∑ r : Fin k,
          ρ.toAlternatingMap (snoc₀ (i.removeNth u) z)
            (f (Function.update X' r (μ Yy (X' r))) (u i)) := by
      simp_rw [Fin.snoc_castSucc, snoc₀_update_castSucc, coboundaryD_succ_snoc_ιMulti]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum.symm
    have hlast_term : coboundaryD ρ k f
          (Function.update (snoc₀ X' (exteriorPower.ιMulti R (p + 1) u)) (Fin.last k)
            (μ Yy (snoc₀ X' (exteriorPower.ιMulti R (p + 1) u) (Fin.last k)))) z =
        (∑ i : Fin (p + 1), (-1 : R) ^ (k + (p + 1 - i.val)) •
          ρ.toAlternatingMap (snoc₀ (i.removeNth u) z) (f X' (ady (u i)))) +
        (∑ i : Fin (p + 1), (-1 : R) ^ (k + (p + 1 - i.val)) • ∑ t : Fin p,
          ρ.toAlternatingMap
            (snoc₀ (Function.update (i.removeNth u) t (ady ((i.removeNth u) t))) z)
            (f X' (u i))) := by
      simp only [Fin.snoc_last, Fin.update_snoc_last]
      have hmul : μ Yy (exteriorPower.ιMulti R (p + 1) u) =
          ∑ a : Fin (p + 1), exteriorPower.ιMulti R (p + 1) (Function.update u a (ady (u a))) :=
        FilippovAlgebra.fundamentalMul_ιMulti_ιMulti R (p + 2) L y u
      rw [hmul]
      have hlin (W : ⋀[R]^(p + 1) L) :
          coboundaryD ρ k f (snoc₀ X' W) z = ((coboundaryD ρ k f).curryRight X' W) z := rfl
      simp_rw [hlin, map_sum, LinearMap.sum_apply, ← hlin, coboundaryD_succ_snoc_ιMulti]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← smul_add, ← Finset.smul_sum, Fin.sum_univ_succAbove _ i]; congr 1
      have hdiag_rem : i.removeNth (Function.update u i (ady (u i))) = i.removeNth u := by
        ext t; simp [Fin.removeNth]
      rw [hdiag_rem, Function.update_self]; congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Function.update_of_ne (Fin.succAbove_ne i t).symm]
      change ρ.toAlternatingMap (snoc₀ (rem₀ i _) z) _ = _
      rw [rem₀_update_succAbove i t u (ady (u (i.succAbove t)))]; rfl
    rw [hcast_sum, hlast_term]
    have hcomm_sum (i : Fin (p + 1)) :
        ρ.toAlternatingMap y (ρ.toAlternatingMap (snoc₀ (i.removeNth u) z) (f X' (u i))) -
          ρ.toAlternatingMap (snoc₀ (i.removeNth u) z) (ρ.toAlternatingMap y (f X' (u i))) -
          (∑ t : Fin p, ρ.toAlternatingMap
            (snoc₀ (Function.update (i.removeNth u) t (ady ((i.removeNth u) t))) z) (f X' (u i))) -
          ρ.toAlternatingMap (snoc₀ (i.removeNth u) (ady z)) (f X' (u i)) = 0 := by
      let w' : Fin (p + 1) → L := snoc₀ (i.removeNth u) z
      have hcomm := congr($(ρ.commutator_eq y w') (f X' (u i)))
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply] at hcomm
      change _ = ∑ d : Fin (p + 1),
        ρ.toAlternatingMap (Function.update w' d (ady (w' d))) (f X' (u i)) at hcomm
      rw [Fin.sum_univ_castSucc] at hcomm
      simp only [w', Fin.snoc_castSucc, snoc₀_update_castSucc, Fin.snoc_last,
        Fin.update_snoc_last] at hcomm
      change (ρ.toAlternatingMap y (ρ.toAlternatingMap w' (f X' (u i))) -
        ρ.toAlternatingMap w' (ρ.toAlternatingMap y (f X' (u i)))) - _ - _ = 0
      rw [hcomm]; abel
    have hgoal : (∑ i : Fin (p + 1), (-1 : R) ^ (k + (p + 1 - i.val)) •
        (ρ.toAlternatingMap y (ρ.toAlternatingMap (snoc₀ (i.removeNth u) z) (f X' (u i))) -
          ρ.toAlternatingMap (snoc₀ (i.removeNth u) z) (ρ.toAlternatingMap y (f X' (u i))) -
          (∑ t : Fin p, ρ.toAlternatingMap
            (snoc₀ (Function.update (i.removeNth u) t (ady ((i.removeNth u) t))) z) (f X' (u i))) -
          ρ.toAlternatingMap (snoc₀ (i.removeNth u) (ady z)) (f X' (u i)))) = 0 := by
      simp_rw [hcomm_sum, smul_zero, Finset.sum_const_zero]
    simp only [map_sub, map_sum, smul_sub, Finset.sum_sub_distrib] at hgoal ⊢
    dsimp only [ady, μ, Yy] at hgoal ⊢; rw [← hgoal]; abel

/-- The Lie derivative $\mathcal{L}_{\mathfrak{Y}}$ commutes with the Takhtajan coboundary
$\partial_\rho$: $\mathcal{L}_{\mathfrak{Y}} \circ \partial_\rho = \partial_\rho \circ
\mathcal{L}_{\mathfrak{Y}}$. -/
theorem lieDerivative_coboundary_comm (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (Y₀ : ⋀[R]^(n - 1) L) (f : AmbientCochain R n L V k) :
    lieDerivative ρ (k + 1) Y₀ (coboundary ρ k f) = coboundary ρ k (lieDerivative ρ k Y₀ f) := by
  simp only [coboundary, LinearMap.add_apply, map_add, lieDerivative_coboundaryA_comm,
    lieDerivative_coboundaryB_comm, lieDerivative_coboundaryC_comm, lieDerivative_coboundaryD_comm]

/-- Degree-one Cartan base identity:
$\partial_\rho(\mathcal{L}_{\mathfrak{X}} f - \iota_{\mathfrak{X}}(\partial_\rho f)) = 0$ on
`AmbientCochain R n L V 0`. -/
theorem coboundary_lieDerivative_sub_contraction_zero
    (ρ : FilippovRepresentation R n L V) (X : ⋀[R]^(n - 1) L) (f : AmbientCochain R n L V 0) :
    coboundary ρ 0 (lieDerivative ρ 0 X f - contraction 0 X (coboundary ρ 0 f)) = 0 := by
  have hlow {m : ℕ} [FilippovAlgebra R m L] (hm : m ≤ 1) (ρ' : FilippovRepresentation R m L V)
      (X' : ⋀[R]^(m - 1) L) (f' : AmbientCochain R m L V 0) :
      coboundary ρ' 0 (lieDerivative ρ' 0 X' f' - contraction 0 X' (coboundary ρ' 0 f')) = 0 := by
    have hdiff : lieDerivative ρ' 0 X' f' - contraction 0 X' (coboundary ρ' 0 f') = 0 := by
      refine MultilinearMap.ext fun Y ↦ LinearMap.ext fun z ↦ ?_; rw [Subsingleton.elim Y ![]]
      have hD0 : coboundaryD ρ' 0 f' (cons₀ X' ![]) z = 0 := by
        rcases m with _ | _ | _ <;> [rfl; rfl; omega]
      simp only [sub_apply, zero_apply, LinearMap.sub_apply, LinearMap.zero_apply,
        lieDerivative_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, contraction_apply]
      rw [coboundary_zero_singleton ρ' f' (cons₀ X' ![]) z, hD0, add_zero]
      dsimp only [cons₀]; rw [Fin.cons_zero]; abel
    rw [hdiff, map_zero]
  rcases n with _ | _ | p
  · exact hlow (by omega) ρ X f
  · exact hlow (by omega) ρ X f
  · let Ψ : ⋀[R]^(p + 1) L →ₗ[R] AmbientCochain R (p + 2) L V 1 :=
      (coboundary ρ 0).comp (lieDerivativeLinear ρ 0 f - contractionLinear 0 (coboundary ρ 0 f))
    suffices hΨ : Ψ = 0 from congr($hΨ X)
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun u ↦ ?_)
    change coboundary ρ 0 (lieDerivative ρ 0 (exteriorPower.ιMulti R (p + 2 - 1) u) f -
      contraction 0 (exteriorPower.ιMulti R (p + 2 - 1) u) (coboundary ρ 0 f)) = 0
    let h_aux (a : Fin p → L) (v : V) : AmbientCochain R (p + 2) L V 0 :=
      ((cochainOneEquiv R L V (p + 2)).symm
        { toFun := fun z ↦ ρ.toAlternatingMap (snoc₀ a z) v
          map_add' := fun z₁ z₂ ↦ by
            simpa only [Fin.update_snoc_last, LinearMap.add_apply] using
              congr($(ρ.toAlternatingMap.map_update_add (snoc₀ a 0) (Fin.last p) z₁ z₂) v)
          map_smul' := fun c z ↦ by
            simpa only [Fin.update_snoc_last, LinearMap.smul_apply, RingHom.id_apply] using
              congr($(ρ.toAlternatingMap.map_update_smul (snoc₀ a 0) (Fin.last p) c z) v) }).val
    have hh_zero (a : Fin p → L) (v : V) : coboundary ρ 0 (h_aux a v) = 0 := by
      refine ambientCochain_succ_ext_ιMulti fun X' w z ↦ ?_; rw [Subsingleton.elim X' ![]]
      change coboundary ρ 0 (h_aux a v) (snoc₀ ![] (exteriorPower.ιMulti R (p + 1) w)) z = 0
      let y : Fin (p + 2) → L := snoc₀ w z
      have hsnoc_y : snoc₀ ![] (exteriorPower.ιMulti R (p + 1) w) =
          ![exteriorPower.ιMulti R (p + 2 - 1) (initTuple (by omega : 1 ≤ p + 2) y)] := by
        ext j; rw [Fin.eq_zero j]; simp [y]
      have hz_y : z = lastElem (by omega : 1 ≤ p + 2) y := by simp [y]
      rw [hsnoc_y, hz_y, coboundary_zero_apply_ιMulti (n := p + 2)]
      change -ρ.toAlternatingMap (snoc₀ a (FilippovAlgebra.bracket R y)) v +
        ∑ i : Fin (p + 2), (-1 : R) ^ (p + 1 - i.val) •
          ρ.toAlternatingMap (i.removeNth y) (ρ.toAlternatingMap (snoc₀ a (y i)) v) = 0
      have hax := congr($(ρ.map_snoc_bracket a y) v)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply] at hax
      rw [show ρ.toAlternatingMap (snoc₀ a (FilippovAlgebra.bracket R y)) v = _ from hax,
        neg_add_cancel]
    have hdecomp : lieDerivative ρ 0 (exteriorPower.ιMulti R (p + 2 - 1) u) f -
          contraction 0 (exteriorPower.ιMulti R (p + 2 - 1) u) (coboundary ρ 0 f) =
        -∑ i : Fin (p + 1), (-1 : R) ^ (p + 1 - i.val) • h_aux (i.removeNth u) (f ![] (u i)) := by
      refine MultilinearMap.ext fun Y ↦ LinearMap.ext fun z ↦ ?_; rw [Subsingleton.elim Y ![]]
      have hcons : Fin.cons (α := fun _ ↦ ⋀[R]^(p + 1 + 1 - 1) L)
          (exteriorPower.ιMulti R (p + 2 - 1) u) ![] =
          snoc₀ ![] (exteriorPower.ιMulti R (p + 2 - 1) u) :=
        funext fun j ↦ by rw [Fin.eq_zero j]; rfl
      simp only [sub_apply, neg_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, lieDerivative_apply, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, contraction_apply]
      rw [coboundary_zero_singleton ρ f _ z, Fin.cons_zero, hcons,
        coboundaryD_snoc_ιMulti (n := p + 2)]
      simp only [ρ.exteriorAct_ιMulti, FilippovAlgebra.adExterior_ιMulti, zero_add,
        FilippovAlgebra.snocRemoveNth_succ]
      dsimp only [h_aux]; simp only [cochainOneEquiv_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
      change ρ.toAlternatingMap u (f ![] z) -
          f ![] (FilippovAlgebra.adAlternating R (p + 2) L u z) -
          (-f ![] (FilippovAlgebra.adAlternating R (p + 2) L u z) +
            ρ.toAlternatingMap u (f ![] z) +
            ∑ i : Fin (p + 1), (-1 : R) ^ (p + 1 - i.val) •
              ρ.toAlternatingMap (Fin.snoc (i.removeNth u) z) (f ![] (u i))) =
        -∑ i : Fin (p + 1), (-1 : R) ^ (p + 1 - i.val) •
          ρ.toAlternatingMap (Fin.snoc (i.removeNth u) z) (f ![] (u i)); abel
    rw [hdecomp, map_neg, map_sum]; simp [map_smul, hh_zero]

/-- Fundamental Takhtajan complex identity $\partial_\rho \circ \partial_\rho = 0$ on ambient
cochains $C_{\mathrm{Leib}}^{k+1}(L; V)$. -/
theorem coboundary_apply_coboundary (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (f : AmbientCochain R n L V k) : coboundary ρ (k + 1) (coboundary ρ k f) = 0 := by
  induction k with
  | zero =>
    refine ext_contraction fun X ↦ ?_; rw [map_zero]
    have h1 := eq_sub_of_add_eq
      (contraction_coboundary_add_coboundary_contraction ρ 0 X (coboundary ρ 0 f))
    rw [h1, lieDerivative_coboundary_comm, ← map_sub]
    exact coboundary_lieDerivative_sub_contraction_zero ρ X f
  | succ r ih =>
    refine ext_contraction fun X ↦ ?_; rw [map_zero]
    have h1 := eq_sub_of_add_eq
      (contraction_coboundary_add_coboundary_contraction ρ (r + 1) X (coboundary ρ (r + 1) f))
    have h2 : lieDerivative ρ (r + 1) X f - contraction (r + 1) X (coboundary ρ (r + 1) f) =
        coboundary ρ r (contraction r X f) := by
      rw [← contraction_coboundary_add_coboundary_contraction ρ r X f]; abel
    rw [h1, lieDerivative_coboundary_comm, ← map_sub, h2]; exact ih (contraction r X f)

@[simp]
theorem coboundary_comp_coboundary (ρ : FilippovRepresentation R n L V) (k : ℕ) :
    (coboundary ρ (k + 1)).comp (coboundary ρ k) = 0 := by
  ext f : 1; exact coboundary_apply_coboundary ρ k f

@[simp]
theorem skewCoboundary_apply_skewCoboundary (ρ : FilippovRepresentation R n L V) (k : ℕ)
    (f : SkewCochain R n L V k) : skewCoboundary ρ (k + 1) (skewCoboundary ρ k f) = 0 :=
  Subtype.ext <| coboundary_apply_coboundary ρ k f.val

@[simp]
theorem skewCoboundary_comp_skewCoboundary (ρ : FilippovRepresentation R n L V) (k : ℕ) :
    (skewCoboundary ρ (k + 1)).comp (skewCoboundary ρ k) = 0 := by
  ext f : 1; exact skewCoboundary_apply_skewCoboundary ρ k f

end CartanCalculus

/-! ### 4. Cocycles, Coboundaries, Cohomology Modules, and Degree-1 Derivations -/

section CohomologyModules
variable {R : Type*} {n : ℕ} {L V : Type*} [CommRing R]
  [AddCommGroup L] [Module R L] [FilippovAlgebra R n L] [AddCommGroup V] [Module R V]

/-- Submodule of `(k + 1)`-cocycles $Z^{k+1}(L; V) := \ker(\partial_\rho : C^{k+1}(L; V) \to
C^{k+2}(L; V))$. -/
noncomputable def cocycles (ρ : FilippovRepresentation R n L V) (k : ℕ) :
    Submodule R (SkewCochain R n L V k) := LinearMap.ker (skewCoboundary ρ k)

@[simp, grind =]
theorem mem_cocycles_iff (ρ : FilippovRepresentation R n L V) (k : ℕ)
    {f : SkewCochain R n L V k} : f ∈ cocycles ρ k ↔ skewCoboundary ρ k f = 0 := Iff.rfl

/-- Submodule of `(k + 1)`-coboundaries $B^{k+1}(L; V) \subseteq C^{k+1}(L; V)$: `{0}` at `k = 0`,
and $\mathrm{im}(\partial_\rho : C^k(L; V) \to C^{k+1}(L; V))$ at `k = r + 1`. -/
noncomputable def coboundaries (ρ : FilippovRepresentation R n L V) :
    (k : ℕ) → Submodule R (SkewCochain R n L V k)
  | 0 => ⊥
  | r + 1 => LinearMap.range (skewCoboundary ρ r)

@[simp]
theorem coboundaries_zero (ρ : FilippovRepresentation R n L V) : coboundaries ρ 0 = ⊥ := by rfl

@[simp]
theorem coboundaries_succ (ρ : FilippovRepresentation R n L V) (r : ℕ) :
    coboundaries ρ (r + 1) = LinearMap.range (skewCoboundary ρ r) := by rfl

/-- Every coboundary is a cocycle: $B^{k+1}(L; V) \subseteq Z^{k+1}(L; V)$. -/
theorem coboundaries_le_cocycles (ρ : FilippovRepresentation R n L V) (k : ℕ) :
    coboundaries ρ k ≤ cocycles ρ k := by
  rcases k with _ | r
  · exact bot_le
  · rintro _ ⟨g, rfl⟩; exact skewCoboundary_apply_skewCoboundary ρ r g

/-- `(k + 1)`-st Takhtajan cohomology `R`-module $\mathcal{H}^{k+1}(L; V) := Z^{k+1}(L; V) /
B^{k+1}(L; V)$ of `L` with coefficients in `ρ`. -/
abbrev cohomology (ρ : FilippovRepresentation R n L V) (k : ℕ) :=
  ↥(cocycles ρ k) ⧸ (coboundaries ρ k).comap (cocycles ρ k).subtype

/-- Explicit characterization of 1-cocycles $f \in Z^1(L; V)$ (`1 ≤ n`). -/
theorem one_cocycle_iff (hn : 1 ≤ n) (ρ : FilippovRepresentation R n L V)
    (f : SkewCochain R n L V 0) :
    f ∈ cocycles ρ 0 ↔ ∀ u : Fin n → L,
      cochainOneEquiv R L V n f (FilippovAlgebra.bracket R u) =
        ∑ i : Fin n, (-1 : R) ^ (n - 1 - i.val) •
          ρ.toAlternatingMap (FilippovAlgebra.removeNth i u) (cochainOneEquiv R L V n f (u i)) := by
  rw [mem_cocycles_iff]; refine Iff.trans ⟨congrArg Subtype.val, Subtype.ext⟩ ?_
  rw [coe_skewCoboundary]; change coboundary ρ 0 f.val = 0 ↔ _; constructor
  · intro h0 u
    have hu := congr(($h0) ![exteriorPower.ιMulti R (n - 1) (initTuple hn u)] (lastElem hn u))
    change coboundary ρ 0 f.val _ _ = 0 at hu
    rw [coboundary_zero_apply_ιMulti hn ρ f.val u] at hu
    exact neg_add_eq_zero.mp hu
  · intro hu; rcases n with _ | q
    · omega
    · refine ambientCochain_succ_ext_ιMulti fun X' w z ↦ ?_; rw [Subsingleton.elim X' ![]]
      change coboundary ρ 0 f.val (snoc₀ ![] (exteriorPower.ιMulti R q w)) z = 0
      let u : Fin (q + 1) → L := snoc₀ w z
      have hsnoc_u : snoc₀ ![] (exteriorPower.ιMulti R q w) =
          ![exteriorPower.ιMulti R (q + 1 - 1) (initTuple (Nat.succ_pos q) u)] := by
        ext j; rw [Fin.eq_zero j]; simp [u]
      have hz_u : z = lastElem (Nat.succ_pos q) u := by simp [u]
      rw [hsnoc_u, hz_u, coboundary_zero_apply_ιMulti (Nat.succ_pos q) ρ f.val u]
      have hu' := hu u; simp only [cochainOneEquiv_apply] at hu'; rw [hu', neg_add_cancel]

/-- A 1-cochain with coefficients in the adjoint representation `adjoint R n L` (`1 ≤ n`) is a
1-cocycle iff the underlying `R`-linear endomorphism is a Filippov derivation of `L`. -/
theorem one_cocycle_adjoint_iff_isDerivation (hn : 1 ≤ n) (f : SkewCochain R n L L 0) :
    f ∈ cocycles (FilippovRepresentation.adjoint R n L) 0 ↔
      FilippovAlgebra.IsDerivation R n (cochainOneEquiv R L L n f) := by
  rw [one_cocycle_iff hn, FilippovAlgebra.isDerivation_iff]; rcases n with _ | q
  · omega
  · refine forall_congr' fun u ↦ ?_; rw [FilippovRepresentation.toAlternatingMap_adjoint]
    refine Eq.to_iff <|
      congrArg (cochainOneEquiv R L L (q + 1) f (FilippovAlgebra.bracket R u) = ·) ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FilippovAlgebra.removeNth_succ, FilippovAlgebra.adAlternating_apply,
      FilippovAlgebra.smul_bracket_snoc_removeNth]

/-- Canonical `R`-linear isomorphism $Z^1(L; L) \simeq_R \mathrm{Der}_R(L)$ (`1 ≤ n`). -/
noncomputable def cocyclesOneAdjointEquiv (hn : 1 ≤ n) :
    ↥(cocycles (FilippovRepresentation.adjoint R n L) 0) ≃ₗ[R]
      ↥(FilippovAlgebra.derivationSubmodule R n L) where
  toFun f := ⟨cochainOneEquiv R L L n f.val,
    (one_cocycle_adjoint_iff_isDerivation hn f.val).mp f.property⟩
  invFun D := ⟨(cochainOneEquiv R L L n).symm D.val,
    (one_cocycle_adjoint_iff_isDerivation hn _).mpr D.property⟩
  left_inv f := Subtype.ext <| (cochainOneEquiv R L L n).left_inv f.val
  right_inv D := Subtype.ext <| (cochainOneEquiv R L L n).right_inv D.val
  map_add' _ _ := rfl; map_smul' _ _ := rfl

end CohomologyModules
end Algebra.FilippovCohomology
