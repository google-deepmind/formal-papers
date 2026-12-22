module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SectionalCategory

/-!
# Simplicial Fibrations, Moore Path Complexes, p-Homotopy, and Pair Strong Homotopy Type

Simplicial interval complexes `I_m`, the simplicial integer line `ℤ`, simplicial (finite)
fibrations, Moore path complexes `PK` and based Moore path complexes `P₀ K`, path-homotopy
(`ArePHomotopic`), and strong homotopy type for simplicial pairs `(K, L)` (Fernández-Ternero,
Macías-Virgós, Minuz, Vilches; Babaee, Mirebrahimi, Fahimi).

## Main declarations

- `intervalComplex`, `intLineComplex`, `SimplicialMap.IsSimplicialFibration`,
  `SimplicialMap.IsSimplicialFiniteFibration`, `IsSimplicialFibration.pullbackFst`,
  `IsSimplicialFiniteFibration.pullbackFst`, and homotopy/strict `secat` equality.
- `MoorePath`, `moorePathComplex`, `mooreInitMap`, `mooreTermMap`, `mooreEndpointProj`,
  `mooreConstMap`, `isSimplicialFiniteFibration_mooreEndpointProj`.
- `ArePHomotopic`, `IsPHomotopyEquiv`, `SamePHomotopyType`, `arePHomotopic_iff_sameContiguityClass`.
- `IsFinite.discreteTCENat_eq_simplicialSecatENat_mooreEndpointProj`, `basedMoorePathComplex`,
  `basedMooreTermMap`, `isSimplicialFiniteFibration_basedMooreTermMap`,
  `IsFinite.simplicialLSCatENat_eq_simplicialSecatENat_basedMooreTermMap`.
- `SimplicialMap.MapsSubcomplex`, `AreContiguousPair`, `SameContiguityClassPair`,
  `IsStrongHomotopyEquivPair`, `SameStrongHomotopyTypePair`.

## References

* Ameneh Babaee, Hanieh Mirebrahimi, Hamid Torabi, Soheila Fahimi, *On Targeted Complexity of
  Discrete Motion*, arXiv:2508.07052 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

private theorem reflTransGen_symm {ι : Type*} {r : ι → ι → Prop}
    (hsym : ∀ ⦃a b⦄, r a b → r b a) {a b : ι} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with | refl => exact .refl | tail _ hbc ih => exact ih.head (hsym hbc)

/-! ### Simplicial intervals, the integer line, and simplicial fibrations -/

section IntervalAndLine

/-- The one-dimensional simplicial interval `I_m` on `Fin (m + 1)` with edges `{i, i + 1}`. -/
def intervalComplex (m : ℕ) : PreAbstractSimplicialComplex (Fin (m + 1)) where
  faces := {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, (a : ℕ) ≤ (b : ℕ) + 1 ∧ (b : ℕ) ≤ (a : ℕ) + 1}
  isRelLowerSet_faces := fun {_} ⟨hne, h⟩ ↦
    ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, fun _ ha _ hb ↦ h _ (hτσ ha) _ (hτσ hb)⟩⟩

theorem intervalComplex_def (m : ℕ) : (intervalComplex m).faces = {σ : Finset (Fin (m + 1)) |
    σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, (a : ℕ) ≤ (b : ℕ) + 1 ∧ (b : ℕ) ≤ (a : ℕ) + 1} := rfl

@[simp, grind =] theorem mem_intervalComplex {m : ℕ} {σ : Finset (Fin (m + 1))} :
    σ ∈ intervalComplex m ↔
      σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, (a : ℕ) ≤ (b : ℕ) + 1 ∧ (b : ℕ) ≤ (a : ℕ) + 1 := Iff.rfl

@[simp] theorem intervalComplex_vertices (m : ℕ) : (intervalComplex m).vertices = Set.univ := by
  ext i; simp [mem_vertices]

/-- Every simplicial interval `I_m` is finite. -/
theorem isFinite_intervalComplex (m : ℕ) : (intervalComplex m).IsFinite := isFinite_of_finite _

/-- Every consecutive pair `{i, i + 1}` is a face of `intervalComplex m`. -/
theorem intervalComplex_step_mem {m : ℕ} (i : Fin m) :
    ({i.castSucc, i.succ} : Finset (Fin (m + 1))) ∈ intervalComplex m := by
  refine ⟨Finset.insert_nonempty _ _, fun a ha b hb ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

/-- The natural one-dimensional triangulation of `ℤ` with edges `{z, z + 1}`. -/
def intLineComplex : PreAbstractSimplicialComplex ℤ where
  faces := {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, |a - b| ≤ 1}
  isRelLowerSet_faces := fun {_} ⟨hne, h⟩ ↦
    ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, fun _ ha _ hb ↦ h _ (hτσ ha) _ (hτσ hb)⟩⟩

theorem intLineComplex_def :
    intLineComplex.faces = {σ : Finset ℤ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, |a - b| ≤ 1} := rfl

@[simp, grind =] theorem mem_intLineComplex {σ : Finset ℤ} :
    σ ∈ intLineComplex ↔ σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, |a - b| ≤ 1 := Iff.rfl

@[simp] theorem intLineComplex_vertices : intLineComplex.vertices = Set.univ := by
  ext z; simp [mem_vertices]

/-- Every consecutive integer pair `{z, z + 1}` is a face of `intLineComplex`. -/
theorem intLineComplex_step_mem (z : ℤ) : ({z, z + 1} : Finset ℤ) ∈ intLineComplex := by
  refine ⟨Finset.insert_nonempty _ _, fun a ha b hb ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rw [abs_le] <;> omega

end IntervalAndLine

private theorem exists_interval_homotopy_of_sameContiguityClass {γ β : Type*} [DecidableEq γ]
    [DecidableEq β] {M : PreAbstractSimplicialComplex γ} {B : PreAbstractSimplicialComplex β}
    {f g : SimplicialMap M B} (h : SameContiguityClass f g) :
    ∃ (m : ℕ) (H : SimplicialMap (M.categoricalProd (intervalComplex m)) B),
      (∀ x, H (x, 0) = f x) ∧ (∀ x, H (x, Fin.last m) = g x) := by
  induction h with
  | refl =>
    exact ⟨0, f.comp (SimplicialMap.fst M (intervalComplex 0)), fun _ ↦ by simp, fun _ ↦ by simp⟩
  | @tail g₁ g₂ _ hg₁₂ ih =>
    obtain ⟨m, H, h0, hlast⟩ := ih
    let toFun : γ × Fin (m + 2) → β := fun p ↦
      if hi : p.2.val ≤ m then H (p.1, ⟨p.2.val, Nat.lt_succ_of_le hi⟩) else g₂ p.1
    refine ⟨m + 1, ⟨toFun, fun ρ hρ ↦ ?_⟩, fun x ↦ by simp [toFun, h0], fun x ↦ by simp [toFun]⟩
    have hρne := ((M.categoricalProd (intervalComplex (m + 1))).isRelLowerSet_faces hρ).1
    by_cases hall : ∀ p ∈ ρ, p.2.val ≤ m
    · let emb : γ × Fin (m + 2) → γ × Fin (m + 1) :=
        fun p ↦ (p.1, ⟨min p.2.val m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
      have hmem : ρ.image emb ∈ M.categoricalProd (intervalComplex m) := by
        refine ⟨by simpa [emb, Finset.image_image, Function.comp_def] using hρ.1,
          (hρne.image _).image _, fun a ha b hb ↦ ?_⟩
        simp only [Finset.mem_image, emb] at ha hb
        obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := ha; obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hb
        have hpq := hρ.2.2 p.2 (Finset.mem_image_of_mem _ hp) q.2 (Finset.mem_image_of_mem _ hq)
        simp only [Nat.min_eq_left (hall p hp), Nat.min_eq_left (hall q hq)]; exact hpq
      convert H.map_face hmem using 1
      rw [Finset.image_image]; exact Finset.image_congr fun p hp ↦ by simp [toFun, emb, hall p hp]
    · push Not at hall; obtain ⟨p₀, hp₀, hp₀gt⟩ := hall
      refine (B.isRelLowerSet_faces (hg₁₂ hρ.1)).2 (fun y hy ↦ ?_) (hρne.image _)
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      have hpq := hρ.2.2 p.2 (Finset.mem_image_of_mem _ hp) p₀.2 (Finset.mem_image_of_mem _ hp₀)
      rcases (show p.2.val = m ∨ p.2.val = m + 1 by omega) with hpm | hpm
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_image_of_mem _ hp, by
          simp only [toFun, hpm, le_refl, ↓reduceDIte]; exact (hlast p.1).symm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p.1, Finset.mem_image_of_mem _ hp, by simp [toFun, hpm]⟩)

namespace SimplicialMap

section Fibrations

universe w u' u v
variable {α' : Type u'} {α : Type u} {β : Type v} [DecidableEq α'] [DecidableEq α] [DecidableEq β]
variable {K' : PreAbstractSimplicialComplex α'} {E : PreAbstractSimplicialComplex α}
variable {B Ω : PreAbstractSimplicialComplex β} {p : SimplicialMap E B}

private abbrev LiftAt {γ : Type*} [DecidableEq γ] (p : SimplicialMap E B)
    (M : PreAbstractSimplicialComplex γ) : Prop :=
  ∀ (m : ℕ) (f : SimplicialMap M E) (H : SimplicialMap (M.categoricalProd (intervalComplex m)) B),
    (∀ x ∈ M.vertices, H (x, 0) = p (f x)) →
      ∃ H' : SimplicialMap (M.categoricalProd (intervalComplex m)) E,
        Set.EqOn (p.comp H') H (M.categoricalProd (intervalComplex m)).vertices ∧
        ∀ x ∈ M.vertices, H' (x, 0) = f x

/-- A simplicial map `p : SimplicialMap E B` is a **simplicial fibration** when it lifts every
homotopy `M.categoricalProd (intervalComplex m) → B` on a `Type w` carrier. -/
def IsSimplicialFibration (p : SimplicialMap E B) : Prop :=
  ∀ (γ : Type w) [DecidableEq γ] (M : PreAbstractSimplicialComplex γ) (m : ℕ)
    (f : SimplicialMap M E) (H : SimplicialMap (M.categoricalProd (intervalComplex m)) B),
    (∀ x ∈ M.vertices, H (x, 0) = p (f x)) →
      ∃ H' : SimplicialMap (M.categoricalProd (intervalComplex m)) E,
        Set.EqOn (p.comp H') H (M.categoricalProd (intervalComplex m)).vertices ∧
        ∀ x ∈ M.vertices, H' (x, 0) = f x

/-- A simplicial map `p : SimplicialMap E B` is a **simplicial finite-fibration** when it lifts
every homotopy `M.categoricalProd (intervalComplex m) → B` from a finite complex `M`. -/
def IsSimplicialFiniteFibration (p : SimplicialMap E B) : Prop :=
  ∀ (γ : Type w) [DecidableEq γ] (M : PreAbstractSimplicialComplex γ), M.IsFinite →
    ∀ (m : ℕ) (f : SimplicialMap M E)
      (H : SimplicialMap (M.categoricalProd (intervalComplex m)) B),
      (∀ x ∈ M.vertices, H (x, 0) = p (f x)) →
        ∃ H' : SimplicialMap (M.categoricalProd (intervalComplex m)) E,
          Set.EqOn (p.comp H') H (M.categoricalProd (intervalComplex m)).vertices ∧
          ∀ x ∈ M.vertices, H' (x, 0) = f x

/-- Every simplicial fibration is a simplicial finite-fibration. -/
theorem IsSimplicialFibration.isSimplicialFiniteFibration (hp : p.IsSimplicialFibration.{w}) :
    p.IsSimplicialFiniteFibration.{w} := fun γ _ M _ m f H h0 ↦ hp γ M m f H h0

/-- The identity simplicial map on any complex is a simplicial fibration. -/
theorem isSimplicialFibration_id (K : PreAbstractSimplicialComplex α) :
    (id K).IsSimplicialFibration.{w} :=
  fun _ _ _ _ _ H h0 ↦ ⟨H, fun _ _ ↦ by simp, fun x hx ↦ by simpa using h0 x hx⟩

private theorem pullbackFst_lift {γ : Type*} [DecidableEq γ] {M : PreAbstractSimplicialComplex γ}
    (g : SimplicialMap K' B) (p : SimplicialMap E B) (hlift : LiftAt p M) :
    LiftAt (PreAbstractSimplicialComplex.pullbackFst g p) M := by
  intro m f H h0
  by_cases hM : M.vertices.Nonempty
  · obtain ⟨x₀, _⟩ := hM
    obtain ⟨H'E, hprojE, h0E⟩ := hlift m ((pullbackSnd g p).comp f) (g.comp H) fun x hx ↦ by
      simp only [comp_apply, h0 x hx, pullbackFst_apply, pullbackSnd_apply]; exact (f x).property
    have heq : Set.EqOn (g ∘ H) (p ∘ H'E) (M.categoricalProd (intervalComplex m)).vertices :=
      fun q hq ↦ by simpa [Function.comp_apply] using (hprojE hq).symm
    refine ⟨pullbackLiftOn g p H H'E heq ⟨f x₀⟩,
      eqOn_pullbackFst_comp_pullbackLiftOn g p H H'E heq ⟨f x₀⟩, fun x hx ↦ ?_⟩
    rw [pullbackLiftOn_apply_of_mem_vertices g p H H'E heq ⟨f x₀⟩ (by simp [hx])]
    exact Subtype.ext (Prod.ext (h0 x hx) (by simpa using h0E x hx))
  · refine ⟨f.comp (fst M (intervalComplex m)), fun q hq ↦ ?_, fun x hx ↦ False.elim (hM ⟨x, hx⟩)⟩
    rw [vertices_categoricalProd] at hq; exact False.elim (hM ⟨q.1, hq.1⟩)

/-- Simplicial fibrations are stable under categorical pullback. -/
theorem IsSimplicialFibration.pullbackFst (hp : p.IsSimplicialFibration.{w})
    (g : SimplicialMap K' B) :
    (PreAbstractSimplicialComplex.pullbackFst g p).IsSimplicialFibration.{w} :=
  fun γ _ M ↦ pullbackFst_lift g p (hp γ M)

/-- Simplicial finite-fibrations are stable under categorical pullback. -/
theorem IsSimplicialFiniteFibration.pullbackFst (hp : p.IsSimplicialFiniteFibration.{w})
    (g : SimplicialMap K' B) :
    (PreAbstractSimplicialComplex.pullbackFst g p).IsSimplicialFiniteFibration.{w} :=
  fun γ _ M hM ↦ pullbackFst_lift g p (hp γ M hM)

private theorem hasStrictSectionOn_of_homotopy_lift {hΩ : Ω ≤ B} (hsec : p.HasHomotopySectionOn hΩ)
    (hlift : LiftAt p Ω) : p.HasStrictSectionOn hΩ := by
  rcases hsec with rfl | ⟨s, hs⟩
  · exact Or.inl rfl
  · obtain ⟨m, H, h0, hlast⟩ := exists_interval_homotopy_of_sameContiguityClass hs
    obtain ⟨H', hproj, _⟩ := hlift m s H fun x _ ↦ by simpa using h0 x
    have hm : ({Fin.last m} : Finset (Fin (m + 1))) ∈ intervalComplex m := by
      rw [← mem_vertices, intervalComplex_vertices]; trivial
    exact Or.inr ⟨H'.comp (prodMk (id Ω) (const Ω (intervalComplex m) (Fin.last m) hm)),
      fun x hx ↦ by simpa [hlast] using hproj (by simp [hx] : (x, Fin.last m) ∈ _)⟩

/-- For a simplicial fibration, homotopy sections and strict sections on any subcomplex coincide. -/
theorem IsSimplicialFibration.hasHomotopySectionOn_iff_hasStrictSectionOn
    (hp : p.IsSimplicialFibration.{v}) (hΩ : Ω ≤ B) :
    p.HasHomotopySectionOn hΩ ↔ p.HasStrictSectionOn hΩ :=
  ⟨fun h ↦ hasStrictSectionOn_of_homotopy_lift h (hp β Ω), HasStrictSectionOn.hasHomotopySectionOn⟩

/-- For a simplicial fibration, homotopy and strict simplicial sectional categories coincide. -/
theorem IsSimplicialFibration.simplicialHsecatENat_eq_simplicialSecatENat
    (hp : p.IsSimplicialFibration.{v}) : p.simplicialHsecatENat = p.simplicialSecatENat :=
  le_antisymm p.simplicialHsecatENat_le_simplicialSecatENat <|
    le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hsec⟩ ↦ simplicialSecatENat_le_iff.mpr
      ⟨Ω, hΩ, hcov, fun i ↦ (hp.hasHomotopySectionOn_iff_hasStrictSectionOn (hΩ i)).mp (hsec i)⟩

/-- For a simplicial finite-fibration, homotopy sections and strict sections coincide on every
finite subcomplex. -/
theorem IsSimplicialFiniteFibration.hasHomotopySectionOn_iff_hasStrictSectionOn
    (hp : p.IsSimplicialFiniteFibration.{v}) (hΩ : Ω ≤ B) (hfin : Ω.IsFinite) :
    p.HasHomotopySectionOn hΩ ↔ p.HasStrictSectionOn hΩ :=
  ⟨fun h ↦ hasStrictSectionOn_of_homotopy_lift h (hp β Ω hfin),
    HasStrictSectionOn.hasHomotopySectionOn⟩

/-- For a simplicial finite-fibration over a finite base, homotopy and strict simplicial sectional
categories coincide. -/
theorem IsSimplicialFiniteFibration.simplicialHsecatENat_eq_simplicialSecatENat
    (hp : p.IsSimplicialFiniteFibration.{v}) (hB : B.IsFinite) :
    p.simplicialHsecatENat = p.simplicialSecatENat :=
  le_antisymm p.simplicialHsecatENat_le_simplicialSecatENat <|
    le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hsec⟩ ↦ simplicialSecatENat_le_iff.mpr
      ⟨Ω, hΩ, hcov, fun i ↦
        (hp.hasHomotopySectionOn_iff_hasStrictSectionOn (hΩ i) (hB.mono (hΩ i))).mp (hsec i)⟩

end Fibrations

end SimplicialMap

/-! ### Simplicial Moore paths and the Moore path complex `PK` -/

section MoorePaths

variable {α : Type*} [DecidableEq α]

/-- A **simplicial Moore path** in `K` is a vertex sequence `ℤ → α` sending every consecutive pair
`{z, z + 1}` to a face of `K` that is eventually constant on both the left and the right. -/
@[ext]
structure MoorePath (K : PreAbstractSimplicialComplex α) where
  /-- The underlying vertex sequence `ℤ → α`. -/
  toFun : ℤ → α
  /-- Consecutive integer values form a face of `K`. -/
  step_mem : ∀ z : ℤ, ({toFun z, toFun (z + 1)} : Finset α) ∈ K
  /-- The path is eventually constant on both the left and the right. -/
  exists_const : ∃ n : ℕ,
    (∀ z : ℤ, z ≤ -(n : ℤ) → toFun z = toFun (-(n : ℤ))) ∧
    (∀ z : ℤ, (n : ℤ) ≤ z → toFun z = toFun (n : ℤ))

namespace MoorePath

variable {K : PreAbstractSimplicialComplex α}

instance instFunLike : FunLike (MoorePath K) ℤ α where
  coe := toFun
  coe_injective _ _ h := MoorePath.ext h

/-- Classical decidable equality on Moore paths, enabling `SimplicialMap` into path complexes. -/
noncomputable instance instDecidableEq : DecidableEq (MoorePath K) := Classical.decEq _

@[simp] theorem coe_mk (f : ℤ → α) (hs hc) : ⇑(MoorePath.mk f hs hc : MoorePath K) = f := rfl

@[simp] theorem toFun_eq_coe (γ : MoorePath K) : γ.toFun = ⇑γ := rfl

/-- A chosen stabilization bound `n : ℕ` beyond which `γ` is constant on `(-∞, -n]` and `[n, ∞)`. -/
noncomputable def constBound (γ : MoorePath K) : ℕ := Classical.choose γ.exists_const

theorem constBound_left (γ : MoorePath K) (z : ℤ) (hz : z ≤ -(γ.constBound : ℤ)) :
    γ z = γ (-(γ.constBound : ℤ)) := (Classical.choose_spec γ.exists_const).1 z hz

theorem constBound_right (γ : MoorePath K) (z : ℤ) (hz : (γ.constBound : ℤ) ≤ z) :
    γ z = γ (γ.constBound : ℤ) := (Classical.choose_spec γ.exists_const).2 z hz

/-- Every value of a Moore path in `K` is an active vertex of `K`. -/
theorem apply_mem_vertices (γ : MoorePath K) (z : ℤ) : γ z ∈ K.vertices :=
  mem_vertices_of_mem (γ.step_mem z) (Finset.mem_insert_self _ _)

/-- The initial (left-stabilized) vertex of a Moore path. -/
noncomputable def initVertex (γ : MoorePath K) : α := γ (-(γ.constBound : ℤ))

/-- The terminal (right-stabilized) vertex of a Moore path. -/
noncomputable def termVertex (γ : MoorePath K) : α := γ (γ.constBound : ℤ)

theorem initVertex_def (γ : MoorePath K) : γ.initVertex = γ (-(γ.constBound : ℤ)) := rfl

theorem termVertex_def (γ : MoorePath K) : γ.termVertex = γ (γ.constBound : ℤ) := rfl

/-- Any left-constant limit value of a Moore path equals its initial vertex. -/
theorem initVertex_eq_of_const_le {γ : MoorePath K} {a : ℤ} {v : α} (h : ∀ z ≤ a, γ z = v) :
    γ.initVertex = v :=
  (γ.constBound_left _ (min_le_right a (-(γ.constBound : ℤ)))).symm.trans (h _ (min_le_left _ _))

/-- Any right-constant limit value of a Moore path equals its terminal vertex. -/
theorem termVertex_eq_of_const_ge {γ : MoorePath K} {b : ℤ} {v : α} (h : ∀ z, b ≤ z → γ z = v) :
    γ.termVertex = v :=
  (γ.constBound_right _ (le_max_right b (γ.constBound : ℤ))).symm.trans (h _ (le_max_left _ _))

theorem initVertex_mem_vertices (γ : MoorePath K) : γ.initVertex ∈ K.vertices :=
  γ.apply_mem_vertices _

theorem termVertex_mem_vertices (γ : MoorePath K) : γ.termVertex ∈ K.vertices :=
  γ.apply_mem_vertices _

/-- The constant Moore path at an active vertex `v` of `K`. -/
def const (v : α) (hv : ({v} : Finset α) ∈ K) : MoorePath K :=
  ⟨fun _ ↦ v, fun _ ↦ by simpa using hv, ⟨0, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩

@[simp] theorem const_apply (v : α) (hv : ({v} : Finset α) ∈ K) (z : ℤ) : const v hv z = v := rfl

@[simp] theorem initVertex_const (v : α) (hv : ({v} : Finset α) ∈ K) :
    (const v hv).initVertex = v := initVertex_eq_of_const_le (a := 0) fun _ _ ↦ rfl

@[simp] theorem termVertex_const (v : α) (hv : ({v} : Finset α) ∈ K) :
    (const v hv).termVertex = v := termVertex_eq_of_const_ge (b := 0) fun _ _ ↦ rfl

/-- The time-reversed Moore path `z ↦ γ (-z)`. -/
def reverse (γ : MoorePath K) : MoorePath K where
  toFun := fun z ↦ γ (-z)
  step_mem := fun z ↦ by
    have h := γ.step_mem (-(z + 1))
    rw [show -(z + 1) + 1 = -z by omega, Finset.pair_comm] at h; exact h
  exists_const := by
    obtain ⟨n, hl, hr⟩ := γ.exists_const
    exact ⟨n, fun z hz ↦ by simpa using hr (-z) (by omega),
      fun z hz ↦ by simpa using hl (-z) (by omega)⟩

@[simp] theorem reverse_apply (γ : MoorePath K) (z : ℤ) : γ.reverse z = γ (-z) := rfl

@[simp] theorem reverse_reverse (γ : MoorePath K) : γ.reverse.reverse = γ :=
  DFunLike.ext _ _ fun z ↦ by simp

@[simp] theorem initVertex_reverse (γ : MoorePath K) : γ.reverse.initVertex = γ.termVertex :=
  initVertex_eq_of_const_le (a := -(γ.constBound : ℤ)) fun z hz ↦ γ.constBound_right (-z) (by omega)

@[simp] theorem termVertex_reverse (γ : MoorePath K) : γ.reverse.termVertex = γ.initVertex :=
  termVertex_eq_of_const_ge (b := (γ.constBound : ℤ)) fun z hz ↦ γ.constBound_left (-z) (by omega)

/-- Concatenation of two Moore paths `γ₁` and `γ₂` with `γ₁.termVertex = γ₂.initVertex`. -/
noncomputable def concat (γ₁ γ₂ : MoorePath K) (h : γ₁.termVertex = γ₂.initVertex) :
    MoorePath K where
  toFun := fun z ↦ if z ≤ (γ₁.constBound : ℤ) then γ₁ z else γ₂ (z - γ₁.constBound - γ₂.constBound)
  step_mem := fun z ↦ by
    set b₁ : ℤ := (γ₁.constBound : ℤ); set b₂ : ℤ := (γ₂.constBound : ℤ)
    by_cases h1 : z < b₁
    · simpa [le_of_lt h1, show z + 1 ≤ b₁ by omega] using γ₁.step_mem z
    · by_cases h2 : z = b₁
      · subst h2
        rw [show b₁ + 1 - b₁ - b₂ = -b₂ + 1 by omega]
        simpa [show ¬ (b₁ + 1 ≤ b₁) by omega, show γ₁ b₁ = γ₂ (-b₂) from h] using γ₂.step_mem (-b₂)
      · rw [show z + 1 - b₁ - b₂ = z - b₁ - b₂ + 1 by omega]
        simpa [show ¬ (z ≤ b₁) by omega, show ¬ (z + 1 ≤ b₁) by omega] using
          γ₂.step_mem (z - b₁ - b₂)
  exists_const := by
    refine ⟨γ₁.constBound + 2 * γ₂.constBound + 1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [show z ≤ (γ₁.constBound : ℤ) by omega,
        show -((γ₁.constBound + 2 * γ₂.constBound + 1 : ℕ) : ℤ) ≤ γ₁.constBound by omega,
        ↓reduceIte]
      exact (γ₁.constBound_left z (by omega)).trans (γ₁.constBound_left _ (by omega)).symm
    · simp only [show ¬ (z ≤ (γ₁.constBound : ℤ)) by omega,
        show ¬ (((γ₁.constBound + 2 * γ₂.constBound + 1 : ℕ) : ℤ) ≤ γ₁.constBound) by omega,
        ↓reduceIte]
      exact (γ₂.constBound_right _ (by omega)).trans (γ₂.constBound_right _ (by omega)).symm

@[simp] theorem initVertex_concat (γ₁ γ₂ : MoorePath K) (h : γ₁.termVertex = γ₂.initVertex) :
    (concat γ₁ γ₂ h).initVertex = γ₁.initVertex :=
  initVertex_eq_of_const_le (a := -(γ₁.constBound : ℤ)) fun z hz ↦ by
    change (if z ≤ (γ₁.constBound : ℤ) then γ₁ z else _) = _
    simp only [show z ≤ (γ₁.constBound : ℤ) by omega, ↓reduceIte]; exact γ₁.constBound_left z hz

@[simp] theorem termVertex_concat (γ₁ γ₂ : MoorePath K) (h : γ₁.termVertex = γ₂.initVertex) :
    (concat γ₁ γ₂ h).termVertex = γ₂.termVertex :=
  termVertex_eq_of_const_ge (b := (γ₁.constBound + 2 * γ₂.constBound + 1 : ℕ)) fun z hz ↦ by
    change (if z ≤ (γ₁.constBound : ℤ) then γ₁ z else _) = _
    simp only [show ¬ (z ≤ (γ₁.constBound : ℤ)) by omega, ↓reduceIte]
    exact γ₂.constBound_right _ (by omega)

end MoorePath

/-- The **Moore path complex** `PK` of `K`: a nonempty finite set `σ` of Moore paths forms a face
iff `σ.image (· z) ∪ σ.image (· (z + 1)) ∈ K` for every `z : ℤ`. -/
def moorePathComplex (K : PreAbstractSimplicialComplex α) :
    PreAbstractSimplicialComplex (MoorePath K) where
  faces := {σ | σ.Nonempty ∧ ∀ z : ℤ, σ.image (fun γ ↦ γ z) ∪ σ.image (fun γ ↦ γ (z + 1)) ∈ K}
  isRelLowerSet_faces := fun {_} ⟨hne, h⟩ ↦
    ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, fun z ↦ (K.isRelLowerSet_faces (h z)).2
      (Finset.union_subset_union (Finset.image_subset_image hτσ) (Finset.image_subset_image hτσ))
      ((hτ.image _).mono Finset.subset_union_left)⟩⟩

theorem moorePathComplex_def (K : PreAbstractSimplicialComplex α) : (moorePathComplex K).faces =
    {σ | σ.Nonempty ∧ ∀ z : ℤ, σ.image (fun γ ↦ γ z) ∪ σ.image (fun γ ↦ γ (z + 1)) ∈ K} := rfl

@[simp, grind =] theorem mem_moorePathComplex {K : PreAbstractSimplicialComplex α}
    {σ : Finset (MoorePath K)} : σ ∈ moorePathComplex K ↔
      σ.Nonempty ∧ ∀ z : ℤ, σ.image (fun γ ↦ γ z) ∪ σ.image (fun γ ↦ γ (z + 1)) ∈ K := Iff.rfl

@[simp] theorem vertices_moorePathComplex (K : PreAbstractSimplicialComplex α) :
    (moorePathComplex K).vertices = Set.univ := by
  ext γ; refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨Finset.singleton_nonempty γ, fun z ↦ ?_⟩⟩
  simpa [Finset.image_singleton, Finset.singleton_union] using γ.step_mem z

private theorem moorePathComplex_eval_mem {K : PreAbstractSimplicialComplex α}
    {σ : Finset (MoorePath K)} (hσ : σ ∈ moorePathComplex K) (z : ℤ) :
    σ.image (fun γ ↦ γ z) ∈ K :=
  (K.isRelLowerSet_faces (hσ.2 z)).2 Finset.subset_union_left (hσ.1.image _)

/-- The initial-vertex projection `α₁ : PK → K` on the Moore path complex. -/
noncomputable def mooreInitMap (K : PreAbstractSimplicialComplex α) :
    SimplicialMap (moorePathComplex K) K :=
  ⟨MoorePath.initVertex, fun σ hσ ↦ by
    convert moorePathComplex_eval_mem hσ (-((σ.sup MoorePath.constBound : ℕ) : ℤ)) using 1
    exact Finset.image_congr fun γ hγ ↦ (γ.constBound_left _
      (by have := Finset.le_sup (f := MoorePath.constBound) hγ; omega)).symm⟩

/-- The terminal-vertex projection `ω₁ : PK → K` on the Moore path complex. -/
noncomputable def mooreTermMap (K : PreAbstractSimplicialComplex α) :
    SimplicialMap (moorePathComplex K) K :=
  ⟨MoorePath.termVertex, fun σ hσ ↦ by
    convert moorePathComplex_eval_mem hσ ((σ.sup MoorePath.constBound : ℕ) : ℤ) using 1
    exact Finset.image_congr fun γ hγ ↦ (γ.constBound_right _
      (by have := Finset.le_sup (f := MoorePath.constBound) hγ; omega)).symm⟩

/-- The joint endpoint projection `p = (α₁, ω₁) : PK → K.categoricalProd K`. -/
noncomputable def mooreEndpointProj (K : PreAbstractSimplicialComplex α) :
    SimplicialMap (moorePathComplex K) (K.categoricalProd K) :=
  SimplicialMap.prodMk (mooreInitMap K) (mooreTermMap K)

@[simp] theorem mooreInitMap_apply (K : PreAbstractSimplicialComplex α) (γ : MoorePath K) :
    mooreInitMap K γ = γ.initVertex := rfl

@[simp] theorem mooreTermMap_apply (K : PreAbstractSimplicialComplex α) (γ : MoorePath K) :
    mooreTermMap K γ = γ.termVertex := rfl

@[simp] theorem mooreEndpointProj_apply (K : PreAbstractSimplicialComplex α) (γ : MoorePath K) :
    mooreEndpointProj K γ = (γ.initVertex, γ.termVertex) := rfl

/-- The constant-path embedding `K → PK` for a nonempty complex `K`. -/
noncomputable def mooreConstMap (K : PreAbstractSimplicialComplex α) (hK : K.vertices.Nonempty) :
    SimplicialMap K (moorePathComplex K) :=
  ⟨fun v ↦ @dite _ (v ∈ K.vertices) (Classical.propDecidable _)
      (fun hv ↦ MoorePath.const v (mem_vertices.mp hv))
      (fun _ ↦ MoorePath.const hK.choose (mem_vertices.mp hK.choose_spec)),
    fun σ hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1.image _, fun z ↦ by
      have heq : ∀ t : ℤ, (σ.image fun v ↦
          @dite _ (v ∈ K.vertices) (Classical.propDecidable _)
            (fun hv ↦ MoorePath.const v (mem_vertices.mp hv))
            (fun _ ↦ MoorePath.const hK.choose (mem_vertices.mp hK.choose_spec))).image
          (fun γ ↦ γ t) = σ := fun t ↦ by
        rw [Finset.image_image]; conv_rhs => rw [← Finset.image_id (s := σ)]
        exact Finset.image_congr fun v hv ↦ by simp [mem_vertices_of_mem hσ hv]
      rw [heq z, heq (z + 1), Finset.union_self]; exact hσ⟩⟩

theorem mooreConstMap_apply_of_mem_vertices {K : PreAbstractSimplicialComplex α}
    (hK : K.vertices.Nonempty) {v : α} (hv : v ∈ K.vertices) :
    mooreConstMap K hK v = MoorePath.const v (mem_vertices.mp hv) := by
  change @dite _ (v ∈ K.vertices) (Classical.propDecidable _) _ _ = _; simp [hv]

theorem eqOn_mooreInitMap_comp_mooreConstMap {K : PreAbstractSimplicialComplex α}
    (hK : K.vertices.Nonempty) :
    Set.EqOn ((mooreInitMap K).comp (mooreConstMap K hK)) (SimplicialMap.id K) K.vertices :=
  fun _ hv ↦ by simp [mooreConstMap_apply_of_mem_vertices hK hv]

theorem eqOn_mooreTermMap_comp_mooreConstMap {K : PreAbstractSimplicialComplex α}
    (hK : K.vertices.Nonempty) :
    Set.EqOn ((mooreTermMap K).comp (mooreConstMap K hK)) (SimplicialMap.id K) K.vertices :=
  fun _ hv ↦ by simp [mooreConstMap_apply_of_mem_vertices hK hv]

theorem eqOn_mooreEndpointProj_comp_mooreConstMap {K : PreAbstractSimplicialComplex α}
    (hK : K.vertices.Nonempty) :
    Set.EqOn ((mooreEndpointProj K).comp (mooreConstMap K hK)) (SimplicialMap.diag K) K.vertices :=
  fun _ hv ↦ by simp [mooreConstMap_apply_of_mem_vertices hK hv]

private theorem exists_uniform_moore_bound {γ : Type*} {M : PreAbstractSimplicialComplex γ}
    {K : PreAbstractSimplicialComplex α} (hM : M.IsFinite)
    (f : SimplicialMap M (moorePathComplex K)) :
    ∃ N : ℕ, ∀ x ∈ M.vertices,
      (∀ z : ℤ, z ≤ -(N : ℤ) → f x z = (f x).initVertex) ∧
      (∀ z : ℤ, (N : ℤ) ≤ z → f x z = (f x).termVertex) := by
  classical
  refine ⟨hM.toFinset.sup fun x ↦ (f x).constBound, fun x hx ↦ ?_⟩
  have hle : (f x).constBound ≤ hM.toFinset.sup fun y ↦ (f y).constBound :=
    Finset.le_sup (f := fun y ↦ (f y).constBound) (hM.mem_toFinset.mpr hx)
  exact ⟨fun z hz ↦ (f x).constBound_left z (by omega),
    fun z hz ↦ (f x).constBound_right z (by omega)⟩

private theorem min_fin_union_mem_categoricalProd {γ : Type*} [DecidableEq γ]
    {M : PreAbstractSimplicialComplex γ} {m : ℕ}
    {ρ : Finset (γ × Fin (m + 1))} (hρ : ρ ∈ M.categoricalProd (intervalComplex m)) (a : ℕ) :
    let step : ℕ → γ × Fin (m + 1) → γ × Fin (m + 1) := fun k p ↦
      (p.1, ⟨min k p.2.val,
        Nat.lt_succ_of_le ((Nat.min_le_right _ _).trans (Nat.lt_succ_iff.mp p.2.isLt))⟩)
    ρ.image (step a) ∪ ρ.image (step (a + 1)) ∈ M.categoricalProd (intervalComplex m) := by
  intro step
  have hne := ((M.categoricalProd (intervalComplex m)).isRelLowerSet_faces hρ).1
  refine ⟨by rw [Finset.image_union, Finset.image_image, Finset.image_image]
             simpa [step, Function.comp_def] using hρ.1,
    (hne.image _).mono Finset.subset_union_left |>.image _, fun u hu v hv ↦ ?_⟩
  simp only [Finset.mem_image, Finset.mem_union] at hu hv
  obtain ⟨_, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩ := hu <;>
    obtain ⟨_, (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩), rfl⟩ := hv <;>
    have hpq := hρ.2.2 p.2 (Finset.mem_image_of_mem _ hp) q.2 (Finset.mem_image_of_mem _ hq) <;>
    dsimp only [step] <;> omega

private theorem union_image_congr {ι : Type*} {ρ : Finset ι} {f₁ f₂ g₁ g₂ : ι → α}
    (h₁ : ∀ x ∈ ρ, f₁ x = g₁ x) (h₂ : ∀ x ∈ ρ, f₂ x = g₂ x) :
    ρ.image f₁ ∪ ρ.image f₂ = ρ.image g₁ ∪ ρ.image g₂ :=
  congrArg₂ (· ∪ ·) (Finset.image_congr h₁) (Finset.image_congr h₂)

end MoorePaths

/-- The endpoint projection `mooreEndpointProj K : PK → K ∏ K` is a simplicial finite-fibration. -/
theorem isSimplicialFiniteFibration_mooreEndpointProj.{w, u} {α : Type u} [DecidableEq α]
    (K : PreAbstractSimplicialComplex α) :
    (mooreEndpointProj K).IsSimplicialFiniteFibration.{w} := by
  intro γ _ M hM m f H h0
  classical
  obtain ⟨N, hN⟩ := exists_uniform_moore_bound hM f
  let clamp : ℕ → Fin (m + 1) → Fin (m + 1) := fun k i ↦
    ⟨min k i.val, Nat.lt_succ_of_le ((Nat.min_le_right _ _).trans (Nat.lt_succ_iff.mp i.isLt))⟩
  have hce : ∀ {k} {i : Fin (m + 1)}, i.val ≤ k → clamp k i = i := fun h ↦
    Fin.ext (Nat.min_eq_right h)
  have hc0 : ∀ {k} {i : Fin (m + 1)}, k = 0 ∨ i = 0 → clamp k i = 0 := by
    rintro k i (rfl | rfl) <;> exact Fin.ext (by simp [clamp])
  let raw : γ × Fin (m + 1) → ℤ → α := fun p z ↦
    if z < -(N : ℤ) then (H (p.1, clamp (Int.toNat (-(N : ℤ) - z)) p.2)).1
    else if (N : ℤ) < z then (H (p.1, clamp (Int.toNat (z - (N : ℤ))) p.2)).2 else f p.1 z
  have hrawL : ∀ x ∈ M.vertices, ∀ (i : Fin (m + 1)) (z : ℤ), z ≤ -(N : ℤ) →
      raw (x, i) z = (H (x, clamp (Int.toNat (-(N : ℤ) - z)) i)).1 := fun x hx i z hz ↦ by
    by_cases hlt : z < -(N : ℤ)
    · simp [raw, hlt]
    · simp only [raw, hlt, show ¬ ((N : ℤ) < z) by omega, ↓reduceIte,
        hc0 (k := Int.toNat (-(N : ℤ) - z)) (Or.inl (by omega))]
      rw [(hN x hx).1 z hz]; exact (congrArg Prod.fst (h0 x hx)).symm
  have hrawR : ∀ x ∈ M.vertices, ∀ (i : Fin (m + 1)) (z : ℤ), (N : ℤ) ≤ z →
      raw (x, i) z = (H (x, clamp (Int.toNat (z - (N : ℤ))) i)).2 := fun x hx i z hz ↦ by
    by_cases hgt : (N : ℤ) < z
    · simp [raw, show ¬ (z < -(N : ℤ)) by omega, hgt]
    · simp only [raw, show ¬ (z < -(N : ℤ)) by omega, hgt, ↓reduceIte,
        hc0 (k := Int.toNat (z - (N : ℤ))) (Or.inl (by omega))]
      rw [(hN x hx).2 z hz]; exact (congrArg Prod.snd (h0 x hx)).symm
  have hface : ∀ {ρ : Finset (γ × Fin (m + 1))}, ρ ∈ M.categoricalProd (intervalComplex m) →
      ∀ z : ℤ, ρ.image (fun p ↦ raw p z) ∪ ρ.image (fun p ↦ raw p (z + 1)) ∈ K := by
    intro ρ hρ z
    have hmv : ∀ {p}, p ∈ ρ → p.1 ∈ M.vertices := fun hp ↦
      mem_vertices_of_mem hρ.1 (Finset.mem_image_of_mem _ hp)
    by_cases hzL : z < -(N : ℤ)
    · let a := Int.toNat (-(N : ℤ) - (z + 1))
      have ha1 : Int.toNat (-(N : ℤ) - z) = a + 1 := by omega
      convert (H.map_face (min_fin_union_mem_categoricalProd hρ a)).1 using 1
      simp only [Finset.image_union, Finset.image_image]; rw [Finset.union_comm]
      exact union_image_congr (fun p hp ↦ by rw [hrawL p.1 (hmv hp) p.2 (z + 1) (by omega)]; rfl)
        (fun p hp ↦ by rw [hrawL p.1 (hmv hp) p.2 z (by omega), ha1]; rfl)
    · by_cases hzR : (N : ℤ) ≤ z
      · let a := Int.toNat (z - (N : ℤ))
        have ha1 : Int.toNat (z + 1 - (N : ℤ)) = a + 1 := by omega
        convert (H.map_face (min_fin_union_mem_categoricalProd hρ a)).2 using 1
        simp only [Finset.image_union, Finset.image_image]
        exact union_image_congr (fun p hp ↦ by rw [hrawR p.1 (hmv hp) p.2 z hzR]; rfl)
          (fun p hp ↦ by rw [hrawR p.1 (hmv hp) p.2 (z + 1) (by omega), ha1]; rfl)
      · convert (f.map_face hρ.1).2 z using 1; simp only [Finset.image_image]
        exact union_image_congr
          (fun _ _ ↦ by simp [raw, hzL, show ¬ ((N : ℤ) < z) by omega])
          (fun _ _ ↦ by
            simp [raw, show ¬ (z + 1 < -(N : ℤ)) by omega, show ¬ ((N : ℤ) < z + 1) by omega])
  let mkPath : (p : γ × Fin (m + 1)) → p.1 ∈ M.vertices → MoorePath K := fun p hx ↦
    ⟨raw p, fun z ↦ by
        have hmem : ({p} : Finset _) ∈ M.categoricalProd (intervalComplex m) := by
          rw [← mem_vertices, vertices_categoricalProd, intervalComplex_vertices]
          exact ⟨hx, trivial⟩
        simpa [Finset.image_singleton, Finset.singleton_union] using hface hmem z,
      ⟨N + m,
        fun z hz ↦ by rw [hrawL p.1 hx p.2 z (by omega), hrawL p.1 hx p.2 _ (by omega),
          hce (by omega), hce (by omega)],
        fun z hz ↦ by rw [hrawR p.1 hx p.2 z (by omega), hrawR p.1 hx p.2 _ (by omega),
          hce (by omega), hce (by omega)]⟩⟩
  let H' : SimplicialMap (M.categoricalProd (intervalComplex m)) (moorePathComplex K) :=
    ⟨fun p ↦ if hx : p.1 ∈ M.vertices then mkPath p hx else f p.1, fun ρ hρ ↦ by
      refine ⟨((M.categoricalProd (intervalComplex m)).isRelLowerSet_faces hρ).1.image _,
        fun z ↦ ?_⟩
      convert hface hρ z using 1; simp only [Finset.image_image]
      have hcongr : ∀ t, ∀ p ∈ ρ, (if hx : p.1 ∈ M.vertices then mkPath p hx else f p.1) t =
          raw p t := fun _ p hp ↦ by
        simp only [mem_vertices_of_mem hρ.1 (Finset.mem_image_of_mem _ hp), ↓reduceDIte,
          mkPath, MoorePath.coe_mk]
      exact union_image_congr (hcongr z) (hcongr (z + 1))⟩
  have hH' : ∀ p (hp : p.1 ∈ M.vertices), H' p = mkPath p hp := fun p hp ↦ by
    change (if hx : p.1 ∈ M.vertices then mkPath p hx else f p.1) = _; simp only [hp, ↓reduceDIte]
  refine ⟨H', fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · rw [vertices_categoricalProd, Set.mem_prod] at hp
    rw [SimplicialMap.comp_apply, mooreEndpointProj_apply, hH' p hp.1]
    exact Prod.ext
      (MoorePath.initVertex_eq_of_const_le (a := -((N + m : ℕ) : ℤ)) fun z hz ↦ by
        change raw p z = (H p).1; rw [hrawL p.1 hp.1 p.2 z (by omega), hce (by omega)])
      (MoorePath.termVertex_eq_of_const_ge (b := ((N + m : ℕ) : ℤ)) fun z hz ↦ by
        change raw p z = (H p).2; rw [hrawR p.1 hp.1 p.2 z (by omega), hce (by omega)])
  · refine DFunLike.ext _ _ fun z ↦ ?_
    rw [hH' (x, 0) hx]; change raw (x, 0) z = f x z
    by_cases hzL : z < -(N : ℤ)
    · rw [hrawL x hx 0 z (by omega), hc0 (Or.inr rfl), h0 x hx, mooreEndpointProj_apply,
        (hN x hx).1 z (by omega)]
    · by_cases hzR : (N : ℤ) < z
      · rw [hrawR x hx 0 z (by omega), hc0 (Or.inr rfl), h0 x hx, mooreEndpointProj_apply,
          (hN x hx).2 z (by omega)]
      · simp [raw, hzL, hzR]

/-! ### Path-homotopy (`ArePHomotopic`) and equivalence with contiguity on finite complexes -/

section PHomotopy

variable {α β γ : Type*} [DecidableEq β]
variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- Two simplicial maps `f, g : SimplicialMap K L` are **path-homotopic** (`p`-homotopic) when
either `K = ⊥` or there exists `H : SimplicialMap K (moorePathComplex L)` whose initial and
terminal vertex projections agree with `f` and `g` on `K.vertices`. -/
def ArePHomotopic (f g : SimplicialMap K L) : Prop :=
  K = ⊥ ∨ ∃ H : SimplicialMap K (moorePathComplex L),
    Set.EqOn ((mooreInitMap L).comp H) f K.vertices ∧
    Set.EqOn ((mooreTermMap L).comp H) g K.vertices

theorem arePHomotopic_iff {f g : SimplicialMap K L} : ArePHomotopic f g ↔
    K = ⊥ ∨ ∃ H : SimplicialMap K (moorePathComplex L),
      Set.EqOn ((mooreInitMap L).comp H) f K.vertices ∧
      Set.EqOn ((mooreTermMap L).comp H) g K.vertices := Iff.rfl

@[simp] theorem arePHomotopic_bot (f g : SimplicialMap (⊥ : PreAbstractSimplicialComplex α) L) :
    ArePHomotopic f g := Or.inl rfl

theorem ArePHomotopic.refl (f : SimplicialMap K L) : ArePHomotopic f f := by
  by_cases hK : K = ⊥
  · exact Or.inl hK
  · obtain ⟨x₀, hx₀⟩ := vertices_nonempty_iff.mpr hK
    have hL : L.vertices.Nonempty := ⟨f x₀, f.map_mem_vertices hx₀⟩
    refine Or.inr ⟨(mooreConstMap L hL).comp f, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
      simp [mooreConstMap_apply_of_mem_vertices hL (f.map_mem_vertices hx)]

/-- Post-composition of a Moore path by a simplicial map. -/
def mapMoorePath [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    (h : SimplicialMap L P) (γ₀ : MoorePath L) : MoorePath P where
  toFun := h ∘ γ₀
  step_mem := fun z ↦ by
    simpa [Finset.image_insert, Finset.image_singleton] using h.map_face (γ₀.step_mem z)
  exists_const := by
    obtain ⟨n, hl, hr⟩ := γ₀.exists_const
    exact ⟨n, fun z hz ↦ congrArg h (hl z hz), fun z hz ↦ congrArg h (hr z hz)⟩

@[simp] theorem mapMoorePath_apply [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    (h : SimplicialMap L P) (γ₀ : MoorePath L) (z : ℤ) : mapMoorePath h γ₀ z = h (γ₀ z) := rfl

@[simp] theorem initVertex_mapMoorePath [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    (h : SimplicialMap L P) (γ₀ : MoorePath L) :
    (mapMoorePath h γ₀).initVertex = h γ₀.initVertex :=
  MoorePath.initVertex_eq_of_const_le (a := -(γ₀.constBound : ℤ)) fun z hz ↦
    congrArg h (γ₀.constBound_left z hz)

@[simp] theorem termVertex_mapMoorePath [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    (h : SimplicialMap L P) (γ₀ : MoorePath L) :
    (mapMoorePath h γ₀).termVertex = h γ₀.termVertex :=
  MoorePath.termVertex_eq_of_const_ge (b := (γ₀.constBound : ℤ)) fun z hz ↦
    congrArg h (γ₀.constBound_right z hz)

/-- Path-homotopy is symmetric. -/
theorem ArePHomotopic.symm {f g : SimplicialMap K L} (h : ArePHomotopic f g) :
    ArePHomotopic g f := by
  rcases h with rfl | ⟨H, hinit, hterm⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨⟨fun x ↦ (H x).reverse, fun σ hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1.image _,
      fun z ↦ ?_⟩⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hmem := (H.map_face hσ).2 (-(z + 1))
      rw [show -(z + 1) + 1 = -z by omega, Finset.union_comm] at hmem
      simpa [Finset.image_image, Function.comp_def] using hmem
    · rw [SimplicialMap.comp_apply]; change (H x).reverse.initVertex = g x; simpa using hterm hx
    · rw [SimplicialMap.comp_apply]; change (H x).reverse.termVertex = f x; simpa using hinit hx

/-- Path-homotopy is preserved under post-composition. -/
theorem ArePHomotopic.comp_left [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    (h : SimplicialMap L P) {f g : SimplicialMap K L} (hfg : ArePHomotopic f g) :
    ArePHomotopic (h.comp f) (h.comp g) := by
  rcases hfg with rfl | ⟨H, hinit, hterm⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨⟨fun x ↦ mapMoorePath h (H x), fun σ hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1.image _,
      fun z ↦ by simpa [Finset.image_union, Finset.image_image, Function.comp_def] using
        h.map_face ((H.map_face hσ).2 z)⟩⟩,
      fun x hx ↦ by
        rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply]
        change (mapMoorePath h (H x)).initVertex = h (f x); simpa using congrArg h (hinit hx),
      fun x hx ↦ by
        rw [SimplicialMap.comp_apply, SimplicialMap.comp_apply]
        change (mapMoorePath h (H x)).termVertex = h (g x); simpa using congrArg h (hterm hx)⟩

/-- Path-homotopy is preserved under pre-composition. -/
theorem ArePHomotopic.comp_right [DecidableEq γ] {P : PreAbstractSimplicialComplex γ}
    {g₁ g₂ : SimplicialMap L P} (hg : ArePHomotopic g₁ g₂) (f : SimplicialMap K L) :
    ArePHomotopic (g₁.comp f) (g₂.comp f) := by
  by_cases hK : K = ⊥
  · exact Or.inl hK
  · rcases hg with rfl | ⟨H, hinit, hterm⟩
    · obtain ⟨x, hx⟩ := vertices_nonempty_iff.mpr hK; exact False.elim (f.map_mem_vertices hx)
    · exact Or.inr ⟨H.comp f, fun x hx ↦ by simpa using hinit (f.map_mem_vertices hx),
        fun x hx ↦ by simpa using hterm (f.map_mem_vertices hx)⟩

/-- Maps in the same contiguity class are path-homotopic (without finiteness hypotheses). -/
theorem SameContiguityClass.arePHomotopic {f g : SimplicialMap K L}
    (h : SameContiguityClass f g) : ArePHomotopic f g := by
  by_cases hK : K = ⊥
  · exact Or.inl hK
  · classical
    obtain ⟨x₀, hx₀⟩ := vertices_nonempty_iff.mpr hK
    obtain ⟨m, H, h0, hlast⟩ := exists_interval_homotopy_of_sameContiguityClass h
    let clamp : ℤ → Fin (m + 1) := fun z ↦
      ⟨min (Int.toNat z) m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    have hstep : ∀ z : ℤ, ({clamp z, clamp (z + 1)} : Finset (Fin (m + 1))) ∈
        intervalComplex m := fun z ↦ ⟨Finset.insert_nonempty _ _, fun a ha b hb ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> dsimp only [clamp] <;> omega⟩
    let mkPath : (x : α) → x ∈ K.vertices → MoorePath L := fun x hx ↦
      ⟨fun z ↦ H (x, clamp z), fun z ↦ by
          have hmem : ({(x, clamp z), (x, clamp (z + 1))} : Finset (α × Fin (m + 1))) ∈
              K.categoricalProd (intervalComplex m) :=
            ⟨by simpa [Finset.image_insert, Finset.image_singleton] using hx,
             by simpa [Finset.image_insert, Finset.image_singleton] using hstep z⟩
          simpa [Finset.image_insert, Finset.image_singleton] using H.map_face hmem,
        ⟨m, fun z hz ↦ by
            rw [show clamp z = 0 from Fin.ext (by simp [clamp]; omega),
              show clamp (-(m : ℤ)) = 0 from Fin.ext (by simp [clamp])],
          fun z hz ↦ by
            rw [show clamp z = Fin.last m from Fin.ext (by simp [clamp]; omega),
              show clamp (m : ℤ) = Fin.last m from Fin.ext (by simp [clamp])]⟩⟩
    let H' : SimplicialMap K (moorePathComplex L) :=
      ⟨fun x ↦ if hx : x ∈ K.vertices then mkPath x hx
          else MoorePath.const (f x₀) (f.map_mem_vertices hx₀),
        fun σ hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1.image _, fun z ↦ by
          have hne := (K.isRelLowerSet_faces hσ).1
          let ρ := σ.image (·, clamp z) ∪ σ.image (·, clamp (z + 1))
          have hρ : ρ ∈ K.categoricalProd (intervalComplex m) :=
            ⟨by simp [ρ, Finset.image_union, Finset.image_image, Function.comp_def, hσ], by
              simpa [ρ, Finset.image_union, Finset.image_image, Function.comp_def,
                Finset.image_const hne, Finset.singleton_union] using hstep z⟩
          convert H.map_face hρ using 1
          rw [Finset.image_union, Finset.image_image, Finset.image_image,
            Finset.image_image, Finset.image_image]
          have hcongr : ∀ t, ∀ x ∈ σ,
              (if hx : x ∈ K.vertices then mkPath x hx
                else MoorePath.const (f x₀) (f.map_mem_vertices hx₀)) t = H (x, clamp t) :=
            fun _ x hx ↦ by simp [mem_vertices_of_mem hσ hx, mkPath]
          exact union_image_congr (hcongr z) (hcongr (z + 1))⟩⟩
    have hH' : ∀ x (hx : x ∈ K.vertices), H' x = mkPath x hx := fun x hx ↦ by
      change (if hx' : x ∈ K.vertices then mkPath x hx' else _) = _; simp only [hx, ↓reduceDIte]
    refine Or.inr ⟨H', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [SimplicialMap.comp_apply, mooreInitMap_apply, hH' x hx]
      exact MoorePath.initVertex_eq_of_const_le (a := 0) fun z hz ↦ by
        simpa [mkPath, show clamp z = 0 from Fin.ext (by simp [clamp]; omega)] using h0 x
    · rw [SimplicialMap.comp_apply, mooreTermMap_apply, hH' x hx]
      exact MoorePath.termVertex_eq_of_const_ge (b := (m : ℤ)) fun z hz ↦ by
        simpa [mkPath, show clamp z = Fin.last m from Fin.ext (by simp [clamp]; omega)] using
          hlast x

/-- On a finite domain, path-homotopy and equality of contiguity classes coincide. -/
theorem arePHomotopic_iff_sameContiguityClass (hK : K.IsFinite) {f g : SimplicialMap K L} :
    ArePHomotopic f g ↔ SameContiguityClass f g := by
  refine ⟨fun h ↦ ?_, SameContiguityClass.arePHomotopic⟩
  rcases h with rfl | ⟨H, hinit, hterm⟩
  · exact .of_eqOn fun _ hx ↦ False.elim hx
  · obtain ⟨N, hN⟩ := exists_uniform_moore_bound hK H
    let slice : ℤ → SimplicialMap K L := fun z ↦ ⟨fun x ↦ H x z, fun σ hσ ↦ by
      simpa [Finset.image_image, Function.comp_def] using
        moorePathComplex_eval_mem (H.map_face hσ) z⟩
    have hstep : ∀ z : ℤ, AreContiguous (slice z) (slice (z + 1)) := fun z σ hσ ↦ by
      simpa [slice, Finset.image_image, Function.comp_def] using (H.map_face hσ).2 z
    have hchain : ∀ k : ℕ, SameContiguityClass (slice (-(N : ℤ))) (slice (-(N : ℤ) + k)) := by
      intro k; induction k with
      | zero => simpa using SameContiguityClass.refl (slice (-(N : ℤ)))
      | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact ih.trans (.of_areContiguous (hstep _))
    have hNN : SameContiguityClass (slice (-(N : ℤ))) (slice (N : ℤ)) := by
      convert hchain (2 * N) using 2; push_cast; omega
    exact hNN.congr_eqOn (fun x hx ↦ by simpa [slice, (hN x hx).1 (-(N : ℤ)) le_rfl] using hinit hx)
      (fun x hx ↦ by simpa [slice, (hN x hx).2 (N : ℤ) le_rfl] using hterm hx)

/-- Path-homotopy is transitive on finite domains (finiteness is essential in general). -/
theorem ArePHomotopic.trans (hK : K.IsFinite) {f g h : SimplicialMap K L}
    (h₁ : ArePHomotopic f g) (h₂ : ArePHomotopic g h) : ArePHomotopic f h :=
  (arePHomotopic_iff_sameContiguityClass hK).mpr
    (((arePHomotopic_iff_sameContiguityClass hK).mp h₁).trans
      ((arePHomotopic_iff_sameContiguityClass hK).mp h₂))

/-- A simplicial map `f : SimplicialMap K L` is a **p-homotopy equivalence** when it admits a
two-sided inverse up to path-homotopy. -/
def IsPHomotopyEquiv [DecidableEq α] (f : SimplicialMap K L) : Prop :=
  ∃ g : SimplicialMap L K, ArePHomotopic (g.comp f) (SimplicialMap.id K) ∧
    ArePHomotopic (f.comp g) (SimplicialMap.id L)

theorem isPHomotopyEquiv_iff [DecidableEq α] {f : SimplicialMap K L} : IsPHomotopyEquiv f ↔
    ∃ g : SimplicialMap L K, ArePHomotopic (g.comp f) (SimplicialMap.id K) ∧
      ArePHomotopic (f.comp g) (SimplicialMap.id L) := Iff.rfl

theorem isPHomotopyEquiv_id [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    IsPHomotopyEquiv (SimplicialMap.id K) :=
  ⟨SimplicialMap.id K, by simpa using ArePHomotopic.refl (SimplicialMap.id K),
    by simpa using ArePHomotopic.refl (SimplicialMap.id K)⟩

/-- Between finite complexes, p-homotopy equivalence coincides with strong homotopy equivalence. -/
theorem isPHomotopyEquiv_iff_isStrongHomotopyEquiv [DecidableEq α] (hK : K.IsFinite)
    (hL : L.IsFinite) {f : SimplicialMap K L} : IsPHomotopyEquiv f ↔ IsStrongHomotopyEquiv f := by
  simp [isPHomotopyEquiv_iff, isStrongHomotopyEquiv_iff,
    arePHomotopic_iff_sameContiguityClass hK, arePHomotopic_iff_sameContiguityClass hL]

/-- Two complexes have the **same p-homotopy type** when there is a p-homotopy equivalence between
them. -/
def SamePHomotopyType [DecidableEq α] (K : PreAbstractSimplicialComplex α)
    (L : PreAbstractSimplicialComplex β) : Prop := ∃ f : SimplicialMap K L, IsPHomotopyEquiv f

theorem samePHomotopyType_iff [DecidableEq α] :
    SamePHomotopyType K L ↔ ∃ f : SimplicialMap K L, IsPHomotopyEquiv f := Iff.rfl

theorem samePHomotopyType_refl [DecidableEq α] (K : PreAbstractSimplicialComplex α) :
    SamePHomotopyType K K := ⟨SimplicialMap.id K, isPHomotopyEquiv_id K⟩

theorem SamePHomotopyType.symm [DecidableEq α] (h : SamePHomotopyType K L) :
    SamePHomotopyType L K := by obtain ⟨f, g, hgf, hfg⟩ := h; exact ⟨g, f, hfg, hgf⟩

theorem SamePHomotopyType.trans [DecidableEq α] [DecidableEq γ]
    {P : PreAbstractSimplicialComplex γ} (hK : K.IsFinite) (hP : P.IsFinite)
    (h₁ : SamePHomotopyType K L) (h₂ : SamePHomotopyType L P) : SamePHomotopyType K P := by
  obtain ⟨f, f', hff'₁, hff'₂⟩ := h₁; obtain ⟨g, g', hgg'₁, hgg'₂⟩ := h₂
  refine ⟨g.comp f, f'.comp g',
    (show ArePHomotopic _ (f'.comp ((SimplicialMap.id L).comp f)) by
      simpa [SimplicialMap.comp_assoc] using (hgg'₁.comp_right f).comp_left f').trans hK
      (by simpa using hff'₁),
    (show ArePHomotopic _ (g.comp ((SimplicialMap.id L).comp g')) by
      simpa [SimplicialMap.comp_assoc] using (hff'₂.comp_right g').comp_left g).trans hP
      (by simpa using hgg'₂)⟩

end PHomotopy

/-! ### Moore path characterizations of discrete TC and simplicial LS category -/

section TCAndLSCatFibrations

variable {α : Type*} [DecidableEq α] {K : PreAbstractSimplicialComplex α}

/-- For a finite complex `K`, discrete topological complexity equals the strict sectional category
of the Moore path endpoint fibration `mooreEndpointProj K : PK → K ∏ K`. -/
theorem IsFinite.discreteTCENat_eq_simplicialSecatENat_mooreEndpointProj (hK : K.IsFinite) :
    K.discreteTCENat = (mooreEndpointProj K).simplicialSecatENat := by
  by_cases hbot : K = ⊥
  · subst hbot; rw [discreteTCENat_bot]
    exact (SimplicialMap.simplicialSecatENat_eq_zero_iff.mpr
      (Or.inl (categoricalProd_bot_left (⊥ : PreAbstractSimplicialComplex α)))).symm
  · have hKne : K.vertices.Nonempty := vertices_nonempty_iff.mpr hbot
    rw [← (isSimplicialFiniteFibration_mooreEndpointProj
        K).simplicialHsecatENat_eq_simplicialSecatENat (hK.categoricalProd hK), discreteTCENat_def]
    have hsec : ∀ {Ω : PreAbstractSimplicialComplex (α × α)} (hΩ : Ω ≤ K.categoricalProd K),
        (SimplicialMap.diag K).HasHomotopySectionOn hΩ ↔
          (mooreEndpointProj K).HasHomotopySectionOn hΩ := fun hΩ ↦ by
      constructor
      · rintro (rfl | ⟨s, hs⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨(mooreConstMap K hKne).comp s, hs.congr_eqOn (fun x hx ↦ by
            simpa using (eqOn_mooreEndpointProj_comp_mooreConstMap hKne
              (s.map_mem_vertices hx)).symm) fun _ _ ↦ rfl⟩
      · rintro (rfl | ⟨s, hs⟩)
        · exact Or.inl rfl
        · have hinitTerm : SameContiguityClass ((mooreInitMap K).comp s)
              ((mooreTermMap K).comp s) :=
            (arePHomotopic_iff_sameContiguityClass ((hK.categoricalProd hK).mono hΩ)).mp
              (Or.inr ⟨s, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
          exact Or.inr ⟨(mooreTermMap K).comp s, (sameContiguityClass_to_categoricalProd_iff.mpr
            ⟨by simpa [← SimplicialMap.comp_assoc, mooreEndpointProj] using hinitTerm.symm,
             .of_eqOn fun _ _ ↦ by simp [mooreEndpointProj]⟩).trans hs⟩
    exact le_antisymm
      (le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hs⟩ ↦ SimplicialMap.simplicialHsecatENat_le_iff.mpr
        ⟨Ω, hΩ, hcov, fun i ↦ (hsec (hΩ i)).mpr (hs i)⟩)
      (le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hs⟩ ↦ SimplicialMap.simplicialHsecatENat_le_iff.mpr
        ⟨Ω, hΩ, hcov, fun i ↦ (hsec (hΩ i)).mp (hs i)⟩)

/-- The **based Moore path complex** `P₀ K` at basepoint `v₀`: the subcomplex of
`moorePathComplex K` consisting of simplices all of whose paths start at `v₀`. -/
def basedMoorePathComplex (K : PreAbstractSimplicialComplex α) (v₀ : α) :
    PreAbstractSimplicialComplex (MoorePath K) where
  faces := {σ | σ ∈ moorePathComplex K ∧ ∀ γ ∈ σ, γ.initVertex = v₀}
  isRelLowerSet_faces := fun {_} ⟨hσ, hinit⟩ ↦
    ⟨((moorePathComplex K).isRelLowerSet_faces hσ).1, fun _ hτσ hτ ↦
      ⟨((moorePathComplex K).isRelLowerSet_faces hσ).2 hτσ hτ, fun _ hγ ↦ hinit _ (hτσ hγ)⟩⟩

theorem basedMoorePathComplex_def (K : PreAbstractSimplicialComplex α) (v₀ : α) :
    (basedMoorePathComplex K v₀).faces =
      {σ | σ ∈ moorePathComplex K ∧ ∀ γ ∈ σ, γ.initVertex = v₀} := rfl

@[simp, grind =] theorem mem_basedMoorePathComplex {v₀ : α} {σ : Finset (MoorePath K)} :
    σ ∈ basedMoorePathComplex K v₀ ↔
      σ ∈ moorePathComplex K ∧ ∀ γ ∈ σ, γ.initVertex = v₀ := Iff.rfl

theorem basedMoorePathComplex_le_moorePathComplex (K : PreAbstractSimplicialComplex α) (v₀ : α) :
    basedMoorePathComplex K v₀ ≤ moorePathComplex K := fun _ hσ ↦ hσ.1

@[simp] theorem vertices_basedMoorePathComplex (K : PreAbstractSimplicialComplex α) (v₀ : α) :
    (basedMoorePathComplex K v₀).vertices = {γ | γ.initVertex = v₀} := by
  ext γ; simp [mem_vertices, mem_basedMoorePathComplex, ← mem_vertices (K := moorePathComplex K)]

/-- The terminal-vertex evaluation map `ω₁ : P₀ K → K` on the based Moore path complex. -/
noncomputable def basedMooreTermMap (K : PreAbstractSimplicialComplex α) (v₀ : α) :
    SimplicialMap (basedMoorePathComplex K v₀) K :=
  (mooreTermMap K).domainRestrict (basedMoorePathComplex_le_moorePathComplex K v₀)

@[simp] theorem basedMooreTermMap_apply (K : PreAbstractSimplicialComplex α) (v₀ : α)
    (γ : MoorePath K) : basedMooreTermMap K v₀ γ = γ.termVertex := by simp [basedMooreTermMap]

end TCAndLSCatFibrations

/-- The based Moore path endpoint map `ω₁ : P₀ K → K` is a simplicial finite-fibration. -/
theorem isSimplicialFiniteFibration_basedMooreTermMap.{w, u} {α : Type u} [DecidableEq α]
    {K : PreAbstractSimplicialComplex α} {v₀ : α} (hv₀ : v₀ ∈ K.vertices) :
    (basedMooreTermMap K v₀).IsSimplicialFiniteFibration.{w} := by
  intro γ _ M hM m f H h0
  let f₁ := f.codomainExtend (basedMoorePathComplex_le_moorePathComplex K v₀)
  let H₁ := SimplicialMap.prodMk
    (SimplicialMap.const (M.categoricalProd (intervalComplex m)) K v₀ (mem_vertices.mp hv₀)) H
  have h0₁ : ∀ x ∈ M.vertices, H₁ (x, 0) = mooreEndpointProj K (f₁ x) := fun x hx ↦ by
    have hfx : (f x).initVertex = v₀ := by
      have := f.map_mem_vertices hx; rwa [vertices_basedMoorePathComplex] at this
    simp [H₁, f₁, hfx, h0 x hx]
  obtain ⟨H'₁, hproj, hinit⟩ :=
    isSimplicialFiniteFibration_mooreEndpointProj K γ M hM m f₁ H₁ h0₁
  refine ⟨⟨H'₁, fun ρ hρ ↦ ⟨H'₁.map_face hρ, fun γ₀ hγ₀ ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hγ₀
      simpa [H₁] using congrArg Prod.fst (hproj (mem_vertices_of_mem hρ hp))⟩⟩,
    fun p hp ↦ by
      rw [SimplicialMap.comp_apply, basedMooreTermMap_apply]; change (H'₁ p).termVertex = H p
      simpa [H₁] using congrArg Prod.snd (hproj hp),
    fun x hx ↦ by change H'₁ (x, 0) = f x; simpa [f₁] using hinit x hx⟩

/-- For a finite connected complex `K` with basepoint `v₀ ∈ K.vertices`, the simplicial
Lusternik--Schnirelmann category equals the strict sectional category of
`basedMooreTermMap K v₀`. -/
theorem IsFinite.simplicialLSCatENat_eq_simplicialSecatENat_basedMooreTermMap {α : Type*}
    [DecidableEq α] {K : PreAbstractSimplicialComplex α} (hK : K.IsFinite)
    (hconn : K.IsConnected) {v₀ : α} (hv₀ : v₀ ∈ K.vertices) :
    K.simplicialLSCatENat = (basedMooreTermMap K v₀).simplicialSecatENat := by
  rw [← (isSimplicialFiniteFibration_basedMooreTermMap
    hv₀).simplicialHsecatENat_eq_simplicialSecatENat hK]
  have hcat : ∀ {Ω : PreAbstractSimplicialComplex α} (hΩ : Ω ≤ K),
      K.IsCategoricalSubcomplex Ω ↔ (basedMooreTermMap K v₀).HasHomotopySectionOn hΩ := by
    intro Ω hΩ; constructor
    · rintro ⟨_, rfl | ⟨v, hv, hcc⟩⟩
      · exact Or.inl rfl
      · have hc₀ : ({MoorePath.const v₀ (mem_vertices.mp hv₀)} : Finset (MoorePath K)) ∈
            basedMoorePathComplex K v₀ := by
          rw [← mem_vertices, vertices_basedMoorePathComplex]; simp
        refine Or.inr ⟨SimplicialMap.const Ω (basedMoorePathComplex K v₀)
            (MoorePath.const v₀ (mem_vertices.mp hv₀)) hc₀, ?_⟩
        rw [show (basedMooreTermMap K v₀).comp (SimplicialMap.const Ω _ _ hc₀) =
            SimplicialMap.const Ω K v₀ (mem_vertices.mp hv₀) from DFunLike.ext _ _ fun _ ↦ by simp]
        exact (SameContiguityClass.const_of_isConnected hconn hv₀ hv).trans hcc.symm
    · rintro (rfl | ⟨s, hs⟩)
      · exact isCategoricalSubcomplex_bot K
      · refine ⟨hΩ, Or.inr ⟨v₀, hv₀, ?_⟩⟩
        let s₁ := s.codomainExtend (basedMoorePathComplex_le_moorePathComplex K v₀)
        have hinitTerm : SameContiguityClass ((mooreInitMap K).comp s₁)
            ((mooreTermMap K).comp s₁) :=
          (arePHomotopic_iff_sameContiguityClass (hK.mono hΩ)).mp
            (Or.inr ⟨s₁, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
        have hinitConst : SameContiguityClass
            (SimplicialMap.const Ω K v₀ (mem_vertices.mp hv₀)) ((mooreInitMap K).comp s₁) :=
          .of_eqOn fun x hx ↦ by
            have hfx : (s x).initVertex = v₀ := by
              have := s.map_mem_vertices hx; rwa [vertices_basedMoorePathComplex] at this
            simp [s₁, hfx]
        have htermEq : (mooreTermMap K).comp s₁ = (basedMooreTermMap K v₀).comp s :=
          DFunLike.ext _ _ fun _ ↦ by simp [s₁]
        exact hs.symm.trans (htermEq ▸ (hinitConst.trans hinitTerm).symm)
  exact le_antisymm
    (le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hs⟩ ↦ simplicialLSCatENat_le_iff.mpr
      ⟨Ω, hcov, fun i ↦ (hcat (hΩ i)).mpr (hs i)⟩)
    (le_iInf₂ fun _ ⟨Ω, hcov, hc⟩ ↦ SimplicialMap.simplicialHsecatENat_le_iff.mpr
      ⟨Ω, fun i ↦ (hc i).le, hcov, fun i ↦ (hcat (hc i).le).mp (hc i)⟩)

/-! ### Simplicial pair maps and strong homotopy type for pairs -/

section SimplicialPairs

variable {α α' α'' : Type*} [DecidableEq α'] [DecidableEq α'']
variable {K L : PreAbstractSimplicialComplex α} {K' L' : PreAbstractSimplicialComplex α'}
variable {K'' L'' : PreAbstractSimplicialComplex α''} {f g : SimplicialMap K K'}

namespace SimplicialMap

/-- A simplicial map `f : SimplicialMap K K'` maps `L` into `L'` when `L.map f ≤ L'`. -/
def MapsSubcomplex (f : SimplicialMap K K') (L : PreAbstractSimplicialComplex α)
    (L' : PreAbstractSimplicialComplex α') : Prop := L.map f ≤ L'

theorem mapsSubcomplex_def (f : SimplicialMap K K') (L : PreAbstractSimplicialComplex α)
    (L' : PreAbstractSimplicialComplex α') : f.MapsSubcomplex L L' ↔ L.map f ≤ L' := Iff.rfl

theorem mapsSubcomplex_iff :
    f.MapsSubcomplex L L' ↔ ∀ ⦃σ : Finset α⦄, σ ∈ L → σ.image f ∈ L' := SimplicialMap.map_le_iff f

theorem MapsSubcomplex.map_face (h : f.MapsSubcomplex L L') {σ : Finset α} (hσ : σ ∈ L) :
    σ.image f ∈ L' := mapsSubcomplex_iff.mp h hσ

theorem MapsSubcomplex.map_mem_vertices (h : f.MapsSubcomplex L L') {v : α} (hv : v ∈ L.vertices) :
    f v ∈ L'.vertices := by simpa [mem_vertices] using h.map_face hv

theorem MapsSubcomplex.id [DecidableEq α] (K L : PreAbstractSimplicialComplex α) :
    (SimplicialMap.id K).MapsSubcomplex L L := mapsSubcomplex_iff.mpr fun _ hσ ↦ by simpa using hσ

theorem MapsSubcomplex.comp {g : SimplicialMap K' K''} (hg : g.MapsSubcomplex L' L'')
    (hf : f.MapsSubcomplex L L') : (g.comp f).MapsSubcomplex L L'' :=
  mapsSubcomplex_iff.mpr fun _ hσ ↦ by simpa [Finset.image_image] using hg.map_face (hf.map_face hσ)

/-- Restriction of a pair map `f : SimplicialMap K K'` to the subcomplexes `L → L'`. -/
def restrictSubcomplex (f : SimplicialMap K K') (h : f.MapsSubcomplex L L') : SimplicialMap L L' :=
  SimplicialMap.ofMapLE f h

@[simp] theorem restrictSubcomplex_apply (f : SimplicialMap K K') (h : f.MapsSubcomplex L L')
    (x : α) : f.restrictSubcomplex h x = f x := congrFun (SimplicialMap.coe_ofMapLE f h) x

end SimplicialMap

/-- Two pair simplicial maps `f, g : (K, L) → (K', L')` are **contiguous as pair maps** when both
map `L` into `L'`, they are contiguous on `K`, and `σ.image f ∪ σ.image g ∈ L'` for all `σ ∈ L`. -/
def AreContiguousPair (L : PreAbstractSimplicialComplex α) (L' : PreAbstractSimplicialComplex α')
    (f g : SimplicialMap K K') : Prop :=
  f.MapsSubcomplex L L' ∧ g.MapsSubcomplex L L' ∧ AreContiguous f g ∧
    ∀ ⦃σ : Finset α⦄, σ ∈ L → σ.image f ∪ σ.image g ∈ L'

theorem areContiguousPair_iff : AreContiguousPair L L' f g ↔
    f.MapsSubcomplex L L' ∧ g.MapsSubcomplex L L' ∧ AreContiguous f g ∧
      ∀ ⦃σ : Finset α⦄, σ ∈ L → σ.image f ∪ σ.image g ∈ L' := Iff.rfl

theorem AreContiguousPair.refl (hf : f.MapsSubcomplex L L') : AreContiguousPair L L' f f :=
  ⟨hf, hf, .refl f, fun _ hσ ↦ by simpa using hf.map_face hσ⟩

theorem AreContiguousPair.symm (h : AreContiguousPair L L' f g) : AreContiguousPair L L' g f :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun _ hσ ↦ by rw [Finset.union_comm]; exact h.2.2.2 hσ⟩

theorem AreContiguousPair.comp_left {h : SimplicialMap K' K''} (hh : h.MapsSubcomplex L' L'')
    (hfg : AreContiguousPair L L' f g) : AreContiguousPair L L'' (h.comp f) (h.comp g) :=
  ⟨hh.comp hfg.1, hh.comp hfg.2.1, hfg.2.2.1.comp_left h, fun _ hσ ↦ by
    simpa [Finset.image_union, Finset.image_image] using hh.map_face (hfg.2.2.2 hσ)⟩

theorem AreContiguousPair.comp_right {g₁ g₂ : SimplicialMap K' K''}
    (hg : AreContiguousPair L' L'' g₁ g₂) (hf : f.MapsSubcomplex L L') :
    AreContiguousPair L L'' (g₁.comp f) (g₂.comp f) :=
  ⟨hg.1.comp hf, hg.2.1.comp hf, hg.2.2.1.comp_right f, fun _ hσ ↦ by
    simpa [Finset.image_image] using hg.2.2.2 (hf.map_face hσ)⟩

theorem AreContiguousPair.restrict (h : AreContiguousPair L L' f g) :
    AreContiguous (f.restrictSubcomplex h.1) (g.restrictSubcomplex h.2.1) := fun _ hσ ↦ by
  rw [show ⇑(f.restrictSubcomplex h.1) = ⇑f from SimplicialMap.coe_ofMapLE f h.1,
    show ⇑(g.restrictSubcomplex h.2.1) = ⇑g from SimplicialMap.coe_ofMapLE g h.2.1]
  exact h.2.2.2 hσ

/-- Two pair simplicial maps `f, g : (K, L) → (K', L')` lie in the **same pair contiguity class**
when `f` maps `L` into `L'` and `f` is linked to `g` by a finite chain of pair-contiguous maps. -/
def SameContiguityClassPair (L : PreAbstractSimplicialComplex α)
    (L' : PreAbstractSimplicialComplex α') (f g : SimplicialMap K K') : Prop :=
  f.MapsSubcomplex L L' ∧ Relation.ReflTransGen (AreContiguousPair L L') f g

theorem sameContiguityClassPair_def : SameContiguityClassPair L L' f g ↔
    f.MapsSubcomplex L L' ∧ Relation.ReflTransGen (AreContiguousPair L L') f g := Iff.rfl

theorem SameContiguityClassPair.mapsSubcomplex_left (h : SameContiguityClassPair L L' f g) :
    f.MapsSubcomplex L L' := h.1

theorem SameContiguityClassPair.mapsSubcomplex_right (h : SameContiguityClassPair L L' f g) :
    g.MapsSubcomplex L L' := by
  rcases h with ⟨hf, hrt⟩
  induction hrt with | refl => exact hf | tail _ hbc _ => exact hbc.2.1

theorem SameContiguityClassPair.refl (hf : f.MapsSubcomplex L L') :
    SameContiguityClassPair L L' f f := ⟨hf, .refl⟩

theorem SameContiguityClassPair.of_areContiguousPair (h : AreContiguousPair L L' f g) :
    SameContiguityClassPair L L' f g := ⟨h.1, .single h⟩

theorem SameContiguityClassPair.trans {h : SimplicialMap K K'}
    (h₁ : SameContiguityClassPair L L' f g) (h₂ : SameContiguityClassPair L L' g h) :
    SameContiguityClassPair L L' f h := ⟨h₁.1, h₁.2.trans h₂.2⟩

theorem SameContiguityClassPair.symm (h : SameContiguityClassPair L L' f g) :
    SameContiguityClassPair L L' g f :=
  ⟨h.mapsSubcomplex_right, reflTransGen_symm (fun _ _ ↦ AreContiguousPair.symm) h.2⟩

theorem SameContiguityClassPair.comp_left {h : SimplicialMap K' K''} (hh : h.MapsSubcomplex L' L'')
    (hfg : SameContiguityClassPair L L' f g) :
    SameContiguityClassPair L L'' (h.comp f) (h.comp g) :=
  ⟨hh.comp hfg.1, Relation.ReflTransGen.lift (fun k : SimplicialMap K K' ↦ h.comp k)
    (fun _ _ hab ↦ hab.comp_left hh) _ _ hfg.2⟩

theorem SameContiguityClassPair.comp_right {g₁ g₂ : SimplicialMap K' K''}
    (hg : SameContiguityClassPair L' L'' g₁ g₂) (hf : f.MapsSubcomplex L L') :
    SameContiguityClassPair L L'' (g₁.comp f) (g₂.comp f) :=
  ⟨hg.1.comp hf, Relation.ReflTransGen.lift (fun g : SimplicialMap K' K'' ↦ g.comp f)
    (fun _ _ hab ↦ hab.comp_right hf) _ _ hg.2⟩

theorem SameContiguityClassPair.comp {g₁ g₂ : SimplicialMap K' K''}
    (hg : SameContiguityClassPair L' L'' g₁ g₂) (hf : SameContiguityClassPair L L' f g) :
    SameContiguityClassPair L L'' (g₁.comp f) (g₂.comp g) :=
  (hf.comp_left hg.1).trans (hg.comp_right hf.mapsSubcomplex_right)

theorem SameContiguityClassPair.sameContiguityClass (h : SameContiguityClassPair L L' f g) :
    SameContiguityClass f g :=
  Relation.ReflTransGen.lift _root_.id (fun _ _ hab ↦ hab.2.2.1) _ _ h.2

theorem SameContiguityClassPair.restrict_sameContiguityClass
    (h : SameContiguityClassPair L L' f g) :
    SameContiguityClass (f.restrictSubcomplex h.mapsSubcomplex_left)
      (g.restrictSubcomplex h.mapsSubcomplex_right) := by
  rcases h with ⟨hf, hrt⟩
  induction hrt with
  | refl => exact .refl _
  | tail _ hbc ih => exact ih.trans (.of_areContiguous hbc.restrict)

/-- A simplicial map `f : SimplicialMap K K'` is a **strong homotopy equivalence of pairs**
`(K, L) → (K', L')` when it maps `L` into `L'` and admits a pair inverse up to pair contiguity. -/
def IsStrongHomotopyEquivPair [DecidableEq α] (L : PreAbstractSimplicialComplex α)
    (L' : PreAbstractSimplicialComplex α') (f : SimplicialMap K K') : Prop :=
  f.MapsSubcomplex L L' ∧ ∃ g : SimplicialMap K' K, g.MapsSubcomplex L' L ∧
    SameContiguityClassPair L L (g.comp f) (SimplicialMap.id K) ∧
    SameContiguityClassPair L' L' (f.comp g) (SimplicialMap.id K')

theorem isStrongHomotopyEquivPair_iff [DecidableEq α] :
    IsStrongHomotopyEquivPair L L' f ↔ f.MapsSubcomplex L L' ∧
      ∃ g : SimplicialMap K' K, g.MapsSubcomplex L' L ∧
        SameContiguityClassPair L L (g.comp f) (SimplicialMap.id K) ∧
        SameContiguityClassPair L' L' (f.comp g) (SimplicialMap.id K') := Iff.rfl

theorem isStrongHomotopyEquivPair_id [DecidableEq α] (K L : PreAbstractSimplicialComplex α) :
    IsStrongHomotopyEquivPair L L (SimplicialMap.id K) :=
  ⟨SimplicialMap.MapsSubcomplex.id K L, SimplicialMap.id K, SimplicialMap.MapsSubcomplex.id K L,
    by simpa using SameContiguityClassPair.refl (SimplicialMap.MapsSubcomplex.id K L),
    by simpa using SameContiguityClassPair.refl (SimplicialMap.MapsSubcomplex.id K L)⟩

theorem IsStrongHomotopyEquivPair.comp [DecidableEq α] {g : SimplicialMap K' K''}
    (hg : IsStrongHomotopyEquivPair L' L'' g) (hf : IsStrongHomotopyEquivPair L L' f) :
    IsStrongHomotopyEquivPair L L'' (g.comp f) := by
  obtain ⟨hgsub, g', hg'sub, hgg'₁, hgg'₂⟩ := hg; obtain ⟨hfsub, f', hf'sub, hff'₁, hff'₂⟩ := hf
  refine ⟨hgsub.comp hfsub, f'.comp g', hf'sub.comp hg'sub,
    (show SameContiguityClassPair L L _ (f'.comp ((SimplicialMap.id K').comp f)) by
      simpa [SimplicialMap.comp_assoc] using (hgg'₁.comp_right hfsub).comp_left hf'sub).trans
      (by simpa using hff'₁),
    (show SameContiguityClassPair L'' L'' _ (g.comp ((SimplicialMap.id K').comp g')) by
      simpa [SimplicialMap.comp_assoc] using (hff'₂.comp_right hg'sub).comp_left hgsub).trans
      (by simpa using hgg'₂)⟩

theorem IsStrongHomotopyEquivPair.isStrongHomotopyEquiv [DecidableEq α]
    (hf : IsStrongHomotopyEquivPair L L' f) : IsStrongHomotopyEquiv f := by
  obtain ⟨_, g, _, hgf, hfg⟩ := hf; exact ⟨g, hgf.sameContiguityClass, hfg.sameContiguityClass⟩

theorem IsStrongHomotopyEquivPair.restrict_isStrongHomotopyEquiv [DecidableEq α]
    (hf : IsStrongHomotopyEquivPair L L' f) :
    IsStrongHomotopyEquiv (f.restrictSubcomplex hf.1) := by
  obtain ⟨hfsub, g, hgsub, hgf, hfg⟩ := hf
  refine ⟨g.restrictSubcomplex hgsub, ?_, ?_⟩
  · exact hgf.restrict_sameContiguityClass.congr_eqOn (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · exact hfg.restrict_sameContiguityClass.congr_eqOn (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Two simplicial pairs `(K, L)` and `(K', L')` have the **same strong homotopy type** when there
is a strong homotopy equivalence of pairs between them. -/
def SameStrongHomotopyTypePair [DecidableEq α] (K L : PreAbstractSimplicialComplex α)
    (K' L' : PreAbstractSimplicialComplex α') : Prop :=
  ∃ f : SimplicialMap K K', IsStrongHomotopyEquivPair L L' f

theorem sameStrongHomotopyTypePair_iff [DecidableEq α] : SameStrongHomotopyTypePair K L K' L' ↔
    ∃ f : SimplicialMap K K', IsStrongHomotopyEquivPair L L' f := Iff.rfl

theorem sameStrongHomotopyTypePair_refl [DecidableEq α] (K L : PreAbstractSimplicialComplex α) :
    SameStrongHomotopyTypePair K L K L := ⟨SimplicialMap.id K, isStrongHomotopyEquivPair_id K L⟩

theorem SameStrongHomotopyTypePair.symm [DecidableEq α] (h : SameStrongHomotopyTypePair K L K' L') :
    SameStrongHomotopyTypePair K' L' K L := by
  obtain ⟨f, hfsub, g, hgsub, hgf, hfg⟩ := h; exact ⟨g, hgsub, f, hfsub, hfg, hgf⟩

theorem SameStrongHomotopyTypePair.trans [DecidableEq α]
    (h₁ : SameStrongHomotopyTypePair K L K' L') (h₂ : SameStrongHomotopyTypePair K' L' K'' L'') :
    SameStrongHomotopyTypePair K L K'' L'' := by
  obtain ⟨f, hf⟩ := h₁; obtain ⟨g, hg⟩ := h₂; exact ⟨g.comp f, hg.comp hf⟩

theorem SameStrongHomotopyTypePair.sameStrongHomotopyType_ambient [DecidableEq α]
    (h : SameStrongHomotopyTypePair K L K' L') : SameStrongHomotopyType K K' := by
  obtain ⟨f, hf⟩ := h; exact ⟨f, hf.isStrongHomotopyEquiv⟩

theorem SameStrongHomotopyTypePair.sameStrongHomotopyType_subcomplex [DecidableEq α]
    (h : SameStrongHomotopyTypePair K L K' L') : SameStrongHomotopyType L L' := by
  obtain ⟨f, hf⟩ := h; exact ⟨f.restrictSubcomplex hf.1, hf.restrict_isStrongHomotopyEquiv⟩

end SimplicialPairs

/-! ### Non-vacuity and separation witnesses on nontrivial carriers -/

section Witnesses

/-- The identity map on the standard `1`-simplex on `Fin 2` is a simplicial fibration. -/
theorem isSimplicialFibration_id_simplex_univ_fin_two :
    (SimplicialMap.id (simplex (Finset.univ : Finset (Fin 2)))).IsSimplicialFibration.{0} :=
  SimplicialMap.isSimplicialFibration_id _

/-- The constant map at `0` on `Δ¹` (`Fin 2`) is not a simplicial finite-fibration. -/
theorem not_isSimplicialFiniteFibration_const_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    ¬ (SimplicialMap.const K K 0
        (singleton_mem_simplex.mpr (Finset.mem_univ 0))).IsSimplicialFiniteFibration.{0} := by
  intro K hfib
  have heq := hfib.simplicialHsecatENat_eq_simplicialSecatENat (isFinite_of_finite K)
  rw [simplicialHsecatENat_const_simplex_univ_fin_two,
    simplicialSecatENat_const_simplex_univ_fin_two] at heq
  exact absurd heq (by decide)

/-- The constant maps at `0` and `1` on `Δ¹` (`Fin 2`) are path-homotopic. -/
theorem arePHomotopic_const_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    ArePHomotopic (SimplicialMap.const K K 0 (singleton_mem_simplex.mpr (Finset.mem_univ 0)))
      (SimplicialMap.const K K 1 (singleton_mem_simplex.mpr (Finset.mem_univ 1))) :=
  sameContiguityClass_const_simplex_univ_fin_two.arePHomotopic

/-- The constant maps at `0` and `1` on the discrete two-point complex are not path-homotopic. -/
theorem not_arePHomotopic_const_simplexBoundary_fin_two :
    let D := simplexBoundary (Finset.univ : Finset (Fin 2))
    ¬ ArePHomotopic (SimplicialMap.const D D 0 (singleton_mem_simplexBoundary_univ_fin_two 0))
      (SimplicialMap.const D D 1 (singleton_mem_simplexBoundary_univ_fin_two 1)) := fun h ↦
  not_sameContiguityClass_const_simplexBoundary_fin_two
    ((arePHomotopic_iff_sameContiguityClass (isFinite_of_finite _)).mp h)

/-- The pair `(Δ¹, {0})` on `Fin 2` has the same pair strong homotopy type as `({0}, {0})`. -/
theorem sameStrongHomotopyTypePair_simplex_ofVertex_fin_two :
    SameStrongHomotopyTypePair (simplex (Finset.univ : Finset (Fin 2))) (ofVertex (0 : Fin 2))
      (ofVertex (0 : Fin 2)) (ofVertex (0 : Fin 2)) := by
  let K := simplex (Finset.univ : Finset (Fin 2)); let P := ofVertex (0 : Fin 2)
  have h0P : ({(0 : Fin 2)} : Finset (Fin 2)) ∈ P := by simp [P]
  have h0K : ({(0 : Fin 2)} : Finset (Fin 2)) ∈ K := singleton_mem_simplex.mpr (Finset.mem_univ 0)
  let f := SimplicialMap.const K P 0 h0P; let g := SimplicialMap.const P K 0 h0K
  have hP : ∀ {σ}, σ ∈ P → σ = {0} := fun hσ ↦ by simpa [P] using hσ
  have hfsub : f.MapsSubcomplex P P :=
    SimplicialMap.mapsSubcomplex_iff.mpr fun _ hσ ↦ by rw [hP hσ]; simp [f, P]
  have hgsub : g.MapsSubcomplex P P :=
    SimplicialMap.mapsSubcomplex_iff.mpr fun _ hσ ↦ by rw [hP hσ]; simp [g, P]
  refine ⟨f, hfsub, g, hgsub, .of_areContiguousPair ⟨hgsub.comp hfsub,
    SimplicialMap.MapsSubcomplex.id K P, ?_, fun _ hσ ↦ by rw [hP hσ]; simp [f, g, P]⟩,
    .of_areContiguousPair ⟨hfsub.comp hgsub, SimplicialMap.MapsSubcomplex.id P P,
      fun _ hσ ↦ by rw [hP hσ]; simp [f, g, P], fun _ hσ ↦ by rw [hP hσ]; simp [f, g, P]⟩⟩
  rw [show g.comp f = SimplicialMap.const K K 0 h0K from DFunLike.ext _ _ fun _ ↦ by simp [f, g]]
  exact (AreContiguous.of_isCone (isCone_simplex (Finset.mem_univ (0 : Fin 2)))
    (SimplicialMap.id K)).symm

/-- The pair `(Δ¹, ∂Δ¹)` on `Fin 2` does not have the same pair strong homotopy type as
`(Δ¹, {0})`. -/
theorem not_sameStrongHomotopyTypePair_simplex_boundary_fin_two :
    ¬ SameStrongHomotopyTypePair (simplex (Finset.univ : Finset (Fin 2)))
      (simplexBoundary (Finset.univ : Finset (Fin 2)))
      (simplex (Finset.univ : Finset (Fin 2))) (ofVertex (0 : Fin 2)) := by
  intro h
  have hsc : (ofVertex (0 : Fin 2)).IsStronglyCollapsible :=
    ⟨0, by simp, .of_eqOn fun x hx ↦ by simp at hx; simp [hx]⟩
  exact not_isStronglyCollapsible_simplexBoundary_univ_fin_two
    (hsc.of_sameStrongHomotopyType h.sameStrongHomotopyType_subcomplex.symm)

end Witnesses

end PreAbstractSimplicialComplex
