module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity

/-!
# Simplicial Sectional Category, Discrete TC, and LS Category

Combinatorial sectional category (`secat` and `hsecat`), discrete topological complexity (`TC`),
and simplicial Lusternik--Schnirelmann category (`scat`) for `PreAbstractSimplicialComplex` and
`PreAbstractSimplicialComplex.SimplicialMap` (Fernández-Ternero, Macías-Virgós, Minuz, Vilches;
González; Babaee, Mirebrahimi, Fahimi).

All invariants are normalized so that a cover by `n + 1` subcomplexes witnesses value `≤ n`, taking
values in `ℕ∞` with `⊤` when no finite cover exists. Because `SimplicialMap Ω E` stores a total
function between ambient vertex types, the empty subcomplex `Ω = ⊥` is guarded explicitly in
`HasStrictSectionOn`, `HasHomotopySectionOn`, and `IsCategoricalSubcomplex` so that empty
subcomplexes remain valid initial objects even over empty ambient vertex types.

## Main declarations

- `SimplicialMap.HasStrictSectionOn`, `SimplicialMap.HasHomotopySectionOn`,
  `SimplicialMap.HasSecatCover`, `SimplicialMap.HasHsecatCover`,
  `SimplicialMap.simplicialSecatENat`, `SimplicialMap.simplicialHsecatENat`,
  `SimplicialMap.simplicialHsecatENat_eq_of_isStrongHomotopyEquiv`,
  `SimplicialMap.simplicialSecatENat_pullbackFst_le`.
- `IsFarberSubcomplex`, `isFarberSubcomplex_iff_fst_snd_sameContiguityClass`,
  `HasDiscreteTCCover`, `discreteTCENat`, `discreteTCENat_eq_zero_iff`,
  `discreteTCENat_eq_of_sameStrongHomotopyType`, `discreteTCENat_eq_top_of_not_isConnected`.
- `IsCategoricalSubcomplex`, `HasLSCatCover`, `simplicialLSCatENat`,
  `simplicialLSCatENat_eq_zero_iff`, `simplicialLSCatENat_eq_of_sameStrongHomotopyType`,
  `simplicialLSCatENat_le_discreteTCENat`, `discreteTCENat_le_simplicialLSCatENat_prod`,
  `IsFinite.exists_hasLSCatCover`, `IsFinite.exists_hasDiscreteTCCover_of_isConnected`.

## References

* Ameneh Babaee, Hanieh Mirebrahimi, Hamid Torabi, Soheila Fahimi, *On Targeted Complexity of
  Discrete Motion*, arXiv:2508.07052 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace PreAbstractSimplicialComplex

private theorem iInf_natCast_le_natCast_iff {P : ℕ → Prop} (hmono : ∀ ⦃m n⦄, m ≤ n → P m → P n)
    {n : ℕ} : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) ≤ (n : ℕ∞) ↔ P n := by
  refine ⟨fun h ↦ ?_, fun hn ↦ iInf_le_of_le n (iInf_le _ hn)⟩
  have hlt : (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) < ((n + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self n)
  rw [iInf_lt_iff] at hlt; obtain ⟨k, hk⟩ := hlt
  rw [iInf_lt_iff] at hk; obtain ⟨hPk, hkn⟩ := hk
  exact hmono (Nat.lt_succ_iff.mp (by exact_mod_cast hkn)) hPk

private theorem iInf_natCast_eq_top_iff {P : ℕ → Prop} :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = ⊤ ↔ ∀ n, ¬ P n := by simp [iInf_eq_top]

private theorem iInf_natCast_eq_zero_iff {P : ℕ → Prop} :
    (⨅ (k : ℕ) (_ : P k), (k : ℕ∞)) = 0 ↔ P 0 := by simp

private theorem cover_zero_eq_self {α : Type*} {L : PreAbstractSimplicialComplex α}
    {Ω : Fin 1 → PreAbstractSimplicialComplex α} (hle : Ω 0 ≤ L)
    (hcov : ∀ σ ∈ L, ∃ i, σ ∈ Ω i) : Ω 0 = L :=
  le_antisymm hle fun σ hσ ↦ by obtain ⟨i, hi⟩ := hcov σ hσ; rwa [Fin.eq_zero i] at hi

private theorem inclusion_eq_id {α : Type*} [DecidableEq α] {K : PreAbstractSimplicialComplex α}
    (h : K ≤ K) : SimplicialMap.inclusion h = SimplicialMap.id K := DFunLike.ext _ _ fun _ ↦ by simp

private theorem comp_inclusion_eq_domainRestrict {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K K' : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : SimplicialMap K L) (h : K' ≤ K) :
    f.comp (SimplicialMap.inclusion h) = f.domainRestrict h := DFunLike.ext _ _ fun _ ↦ by simp

private theorem const_comp_eq_const {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ} (f : SimplicialMap K L) (v : γ)
    (hv : ({v} : Finset γ) ∈ P) :
    (SimplicialMap.const L P v hv).comp f = SimplicialMap.const K P v hv :=
  DFunLike.ext _ _ fun _ ↦ by simp

private theorem comp_const_eq_const {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {P : PreAbstractSimplicialComplex γ} (g : SimplicialMap L P) (v : β)
    (hv : ({v} : Finset β) ∈ L) (hgv : ({g v} : Finset γ) ∈ P) :
    g.comp (SimplicialMap.const K L v hv) = SimplicialMap.const K P (g v) hgv :=
  DFunLike.ext _ _ fun _ ↦ by simp

private theorem map_mem_vertices_of_mem_inf_comap {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {Ω : PreAbstractSimplicialComplex β}
    {f : α → β} {v : α} (hv : v ∈ (K ⊓ Ω.comap f).vertices) : f v ∈ Ω.vertices := by
  simpa [mem_vertices] using mem_comap.mp hv.2

private theorem exists_cover_mono {α : Type*} {K : PreAbstractSimplicialComplex α}
    {P : PreAbstractSimplicialComplex α → Prop} {m n : ℕ} (hmn : m ≤ n)
    (h : ∃ Ω : Fin (m + 1) → PreAbstractSimplicialComplex α,
      (∀ σ ∈ K, ∃ i, σ ∈ Ω i) ∧ ∀ i, P (Ω i)) :
    ∃ Ω : Fin (n + 1) → PreAbstractSimplicialComplex α,
      (∀ σ ∈ K, ∃ i, σ ∈ Ω i) ∧ ∀ i, P (Ω i) := by
  obtain ⟨Ω, hcov, hP⟩ := h
  refine ⟨fun i ↦ Ω ⟨min i.val m, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
    fun σ hσ ↦ ?_, fun i ↦ hP _⟩
  obtain ⟨i, hi⟩ := hcov σ hσ
  refine ⟨Fin.castLE (Nat.succ_le_succ hmn) i, ?_⟩
  have hmin : min i.val m = i.val := Nat.min_eq_left (Nat.lt_succ_iff.mp i.isLt)
  simpa [Fin.castLE, hmin] using hi

/-! ### Simplicial strict and homotopy sections and sectional category -/

namespace SimplicialMap

section SectionalCategory

variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β]
variable {E : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- A simplicial map `p : SimplicialMap E L` has a **strict section** on a subcomplex `Ω ≤ L` when
either `Ω = ⊥` or there exists `s : SimplicialMap Ω E` with `p ∘ s = id` on `Ω.vertices`. -/
def HasStrictSectionOn (p : SimplicialMap E L)
    {Ω : PreAbstractSimplicialComplex β} (hΩ : Ω ≤ L) : Prop :=
  Ω = ⊥ ∨ ∃ s : SimplicialMap Ω E, Set.EqOn (p.comp s) (inclusion hΩ) Ω.vertices

/-- A simplicial map `p : SimplicialMap E L` has a **homotopy section** on a subcomplex `Ω ≤ L`
when either `Ω = ⊥` or there exists `s : SimplicialMap Ω E` with `p.comp s` in the contiguity class
of the inclusion `Ω ≤ L`. -/
def HasHomotopySectionOn (p : SimplicialMap E L)
    {Ω : PreAbstractSimplicialComplex β} (hΩ : Ω ≤ L) : Prop :=
  Ω = ⊥ ∨ ∃ s : SimplicialMap Ω E, SameContiguityClass (p.comp s) (inclusion hΩ)

theorem hasStrictSectionOn_iff {p : SimplicialMap E L} {Ω : PreAbstractSimplicialComplex β}
    (hΩ : Ω ≤ L) :
    p.HasStrictSectionOn hΩ ↔
      Ω = ⊥ ∨ ∃ s : SimplicialMap Ω E, Set.EqOn (p.comp s) (inclusion hΩ) Ω.vertices := Iff.rfl

theorem hasHomotopySectionOn_iff {p : SimplicialMap E L} {Ω : PreAbstractSimplicialComplex β}
    (hΩ : Ω ≤ L) :
    p.HasHomotopySectionOn hΩ ↔
      Ω = ⊥ ∨ ∃ s : SimplicialMap Ω E, SameContiguityClass (p.comp s) (inclusion hΩ) := Iff.rfl

theorem hasStrictSectionOn_iff_of_ne_bot {p : SimplicialMap E L}
    {Ω : PreAbstractSimplicialComplex β} (hΩ : Ω ≤ L) (hne : Ω ≠ ⊥) :
    p.HasStrictSectionOn hΩ ↔
      ∃ s : SimplicialMap Ω E, Set.EqOn (p.comp s) (inclusion hΩ) Ω.vertices := by
  simp [hasStrictSectionOn_iff, hne]

theorem hasHomotopySectionOn_iff_of_ne_bot {p : SimplicialMap E L}
    {Ω : PreAbstractSimplicialComplex β} (hΩ : Ω ≤ L) (hne : Ω ≠ ⊥) :
    p.HasHomotopySectionOn hΩ ↔
      ∃ s : SimplicialMap Ω E, SameContiguityClass (p.comp s) (inclusion hΩ) := by
  simp [hasHomotopySectionOn_iff, hne]

@[simp] theorem hasStrictSectionOn_bot (p : SimplicialMap E L)
    (hΩ : (⊥ : PreAbstractSimplicialComplex β) ≤ L) : p.HasStrictSectionOn hΩ := Or.inl rfl

@[simp] theorem hasHomotopySectionOn_bot (p : SimplicialMap E L)
    (hΩ : (⊥ : PreAbstractSimplicialComplex β) ≤ L) : p.HasHomotopySectionOn hΩ := Or.inl rfl

/-- Every strict section on a subcomplex is in particular a homotopy section. -/
theorem HasStrictSectionOn.hasHomotopySectionOn {p : SimplicialMap E L}
    {Ω : PreAbstractSimplicialComplex β} {hΩ : Ω ≤ L} (h : p.HasStrictSectionOn hΩ) :
    p.HasHomotopySectionOn hΩ := h.elim Or.inl fun ⟨s, hs⟩ ↦ Or.inr ⟨s, .of_eqOn hs⟩

/-- Strict sections restrict to smaller subcomplexes. -/
theorem HasStrictSectionOn.mono {p : SimplicialMap E L}
    {Ω Ω' : PreAbstractSimplicialComplex β} {hΩ : Ω ≤ L}
    (h : p.HasStrictSectionOn hΩ) (hsub : Ω' ≤ Ω) : p.HasStrictSectionOn (hsub.trans hΩ) := by
  rcases h with rfl | ⟨s, hs⟩
  · exact Or.inl (le_bot_iff.mp hsub)
  · exact Or.inr ⟨s.domainRestrict hsub, fun x hx ↦ by simpa using hs (vertices_mono hsub hx)⟩

/-- Homotopy sections restrict to smaller subcomplexes. -/
theorem HasHomotopySectionOn.mono {p : SimplicialMap E L}
    {Ω Ω' : PreAbstractSimplicialComplex β} {hΩ : Ω ≤ L}
    (h : p.HasHomotopySectionOn hΩ) (hsub : Ω' ≤ Ω) : p.HasHomotopySectionOn (hsub.trans hΩ) := by
  rcases h with rfl | ⟨s, hs⟩
  · exact Or.inl (le_bot_iff.mp hsub)
  · refine Or.inr ⟨s.domainRestrict hsub, ?_⟩
    rw [show p.comp (s.domainRestrict hsub) = (p.comp s).domainRestrict hsub from
        DFunLike.ext _ _ fun _ ↦ by simp,
      show inclusion (hsub.trans hΩ) = (inclusion hΩ).domainRestrict hsub from
        DFunLike.ext _ _ fun _ ↦ by simp]
    exact hs.domainRestrict hsub

/-- A strict section of `p.comp q` pushes forward along `q` to a strict section of `p`. -/
theorem HasStrictSectionOn.of_comp_right [DecidableEq γ] {E' : PreAbstractSimplicialComplex γ}
    {p : SimplicialMap E L} {q : SimplicialMap E' E} {Ω : PreAbstractSimplicialComplex β}
    {hΩ : Ω ≤ L} (h : (p.comp q).HasStrictSectionOn hΩ) : p.HasStrictSectionOn hΩ :=
  h.elim Or.inl fun ⟨s, hs⟩ ↦ Or.inr ⟨q.comp s, by simpa [comp_assoc] using hs⟩

/-- A homotopy section of `p.comp q` pushes forward along `q` to a homotopy section of `p`. -/
theorem HasHomotopySectionOn.of_comp_right [DecidableEq γ] {E' : PreAbstractSimplicialComplex γ}
    {p : SimplicialMap E L} {q : SimplicialMap E' E} {Ω : PreAbstractSimplicialComplex β}
    {hΩ : Ω ≤ L} (h : (p.comp q).HasHomotopySectionOn hΩ) : p.HasHomotopySectionOn hΩ :=
  h.elim Or.inl fun ⟨s, hs⟩ ↦ Or.inr ⟨q.comp s, by simpa [comp_assoc] using hs⟩

/-- Existence of a homotopy section on a subcomplex depends only on the contiguity class of `p`. -/
theorem HasHomotopySectionOn.of_sameContiguityClass {p p' : SimplicialMap E L}
    {Ω : PreAbstractSimplicialComplex β} {hΩ : Ω ≤ L}
    (hp : p.HasHomotopySectionOn hΩ) (h : SameContiguityClass p p') :
    p'.HasHomotopySectionOn hΩ :=
  hp.elim Or.inl fun ⟨s, hs⟩ ↦ Or.inr ⟨s, (h.symm.comp_right s).trans hs⟩

/-- A simplicial map `p : SimplicialMap E L` admits a **strict sectional category cover** of size
`n + 1` when `L` is covered by `n + 1` subcomplexes on each of which `p` admits a strict section. -/
def HasSecatCover (p : SimplicialMap E L) (n : ℕ) : Prop :=
  ∃ (Ω : Fin (n + 1) → PreAbstractSimplicialComplex β) (hΩ : ∀ i, Ω i ≤ L),
    (∀ σ ∈ L, ∃ i, σ ∈ Ω i) ∧ ∀ i, p.HasStrictSectionOn (hΩ i)

/-- A simplicial map `p : SimplicialMap E L` admits a **homotopy sectional category cover** of size
`n + 1` when `L` is covered by `n + 1` subcomplexes on each of which `p` admits a homotopy
section. -/
def HasHsecatCover (p : SimplicialMap E L) (n : ℕ) : Prop :=
  ∃ (Ω : Fin (n + 1) → PreAbstractSimplicialComplex β) (hΩ : ∀ i, Ω i ≤ L),
    (∀ σ ∈ L, ∃ i, σ ∈ Ω i) ∧ ∀ i, p.HasHomotopySectionOn (hΩ i)

theorem hasSecatCover_iff {p : SimplicialMap E L} {n : ℕ} :
    p.HasSecatCover n ↔
      ∃ (Ω : Fin (n + 1) → PreAbstractSimplicialComplex β) (hΩ : ∀ i, Ω i ≤ L),
        (∀ σ ∈ L, ∃ i, σ ∈ Ω i) ∧ ∀ i, p.HasStrictSectionOn (hΩ i) := Iff.rfl

theorem hasHsecatCover_iff {p : SimplicialMap E L} {n : ℕ} :
    p.HasHsecatCover n ↔
      ∃ (Ω : Fin (n + 1) → PreAbstractSimplicialComplex β) (hΩ : ∀ i, Ω i ≤ L),
        (∀ σ ∈ L, ∃ i, σ ∈ Ω i) ∧ ∀ i, p.HasHomotopySectionOn (hΩ i) := Iff.rfl

/-- Strict sectional category covers are monotone in the cover bound. -/
theorem HasSecatCover.mono {p : SimplicialMap E L} {m n : ℕ} (hmn : m ≤ n)
    (h : p.HasSecatCover m) : p.HasSecatCover n := by
  obtain ⟨Ω, hΩ, hcov, hsec⟩ := h
  obtain ⟨Ω', hcov', hP⟩ := exists_cover_mono (P := fun U ↦ ∃ hU : U ≤ L, p.HasStrictSectionOn hU)
    hmn ⟨Ω, hcov, fun i ↦ ⟨hΩ i, hsec i⟩⟩
  exact ⟨Ω', fun i ↦ (hP i).1, hcov', fun i ↦ (hP i).2⟩

/-- Homotopy sectional category covers are monotone in the cover bound. -/
theorem HasHsecatCover.mono {p : SimplicialMap E L} {m n : ℕ} (hmn : m ≤ n)
    (h : p.HasHsecatCover m) : p.HasHsecatCover n := by
  obtain ⟨Ω, hΩ, hcov, hsec⟩ := h
  obtain ⟨Ω', hcov', hP⟩ := exists_cover_mono (P := fun U ↦ ∃ hU : U ≤ L, p.HasHomotopySectionOn hU)
    hmn ⟨Ω, hcov, fun i ↦ ⟨hΩ i, hsec i⟩⟩
  exact ⟨Ω', fun i ↦ (hP i).1, hcov', fun i ↦ (hP i).2⟩

/-- Every strict sectional category cover is a homotopy sectional category cover. -/
theorem HasSecatCover.hasHsecatCover {p : SimplicialMap E L} {n : ℕ} (h : p.HasSecatCover n) :
    p.HasHsecatCover n := by
  obtain ⟨Ω, hΩ, hcov, hsec⟩ := h
  exact ⟨Ω, hΩ, hcov, fun i ↦ (hsec i).hasHomotopySectionOn⟩

/-- The normalized **strict simplicial sectional category** `secat(p) ∈ ℕ∞`, defined as the
smallest `n` such that `L` can be covered by `n + 1` subcomplexes on each of which `p` admits a
strict section (or `⊤` if no finite cover exists). -/
noncomputable def simplicialSecatENat (p : SimplicialMap E L) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : p.HasSecatCover n), (n : ℕ∞)

/-- The normalized **homotopy simplicial sectional category** `hsecat(p) ∈ ℕ∞`, defined as the
smallest `n` such that `L` can be covered by `n + 1` subcomplexes on each of which `p` admits a
homotopy section (or `⊤` if no finite cover exists). -/
noncomputable def simplicialHsecatENat (p : SimplicialMap E L) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : p.HasHsecatCover n), (n : ℕ∞)

theorem simplicialSecatENat_def (p : SimplicialMap E L) :
    p.simplicialSecatENat = ⨅ (n : ℕ) (_ : p.HasSecatCover n), (n : ℕ∞) := rfl

theorem simplicialHsecatENat_def (p : SimplicialMap E L) :
    p.simplicialHsecatENat = ⨅ (n : ℕ) (_ : p.HasHsecatCover n), (n : ℕ∞) := rfl

theorem simplicialSecatENat_le_iff {p : SimplicialMap E L} {n : ℕ} :
    p.simplicialSecatENat ≤ (n : ℕ∞) ↔ p.HasSecatCover n :=
  iInf_natCast_le_natCast_iff fun _ _ hmn ↦ HasSecatCover.mono hmn

theorem simplicialHsecatENat_le_iff {p : SimplicialMap E L} {n : ℕ} :
    p.simplicialHsecatENat ≤ (n : ℕ∞) ↔ p.HasHsecatCover n :=
  iInf_natCast_le_natCast_iff fun _ _ hmn ↦ HasHsecatCover.mono hmn

theorem simplicialSecatENat_eq_top_iff {p : SimplicialMap E L} :
    p.simplicialSecatENat = ⊤ ↔ ∀ n, ¬ p.HasSecatCover n := iInf_natCast_eq_top_iff

theorem simplicialHsecatENat_eq_top_iff {p : SimplicialMap E L} :
    p.simplicialHsecatENat = ⊤ ↔ ∀ n, ¬ p.HasHsecatCover n := iInf_natCast_eq_top_iff

/-- A simplicial map has strict sectional category `0` iff it admits a global strict section. -/
theorem simplicialSecatENat_eq_zero_iff {p : SimplicialMap E L} :
    p.simplicialSecatENat = 0 ↔ p.HasStrictSectionOn le_rfl := by
  rw [simplicialSecatENat_def, iInf_natCast_eq_zero_iff]
  refine ⟨fun ⟨Ω, hΩ, hcov, hsec⟩ ↦ ?_,
    fun h ↦ ⟨fun _ ↦ L, fun _ ↦ le_rfl, fun _ hσ ↦ ⟨0, hσ⟩, fun _ ↦ h⟩⟩
  have heq : Ω 0 = L := cover_zero_eq_self (hΩ 0) hcov
  subst heq; exact hsec 0

/-- A simplicial map has homotopy sectional category `0` iff it admits a global homotopy section. -/
theorem simplicialHsecatENat_eq_zero_iff {p : SimplicialMap E L} :
    p.simplicialHsecatENat = 0 ↔ p.HasHomotopySectionOn le_rfl := by
  rw [simplicialHsecatENat_def, iInf_natCast_eq_zero_iff]
  refine ⟨fun ⟨Ω, hΩ, hcov, hsec⟩ ↦ ?_,
    fun h ↦ ⟨fun _ ↦ L, fun _ ↦ le_rfl, fun _ hσ ↦ ⟨0, hσ⟩, fun _ ↦ h⟩⟩
  have heq : Ω 0 = L := cover_zero_eq_self (hΩ 0) hcov
  subst heq; exact hsec 0

@[simp] theorem simplicialSecatENat_id (K : PreAbstractSimplicialComplex α) :
    (id K).simplicialSecatENat = 0 :=
  simplicialSecatENat_eq_zero_iff.mpr <| Or.inr ⟨id K, fun _ _ ↦ by simp⟩

@[simp] theorem simplicialHsecatENat_id (K : PreAbstractSimplicialComplex α) :
    (id K).simplicialHsecatENat = 0 :=
  simplicialHsecatENat_eq_zero_iff.mpr <| Or.inr ⟨id K, .of_eqOn fun _ _ ↦ by simp⟩

/-- Homotopy sectional category is bounded above by strict sectional category. -/
theorem simplicialHsecatENat_le_simplicialSecatENat (p : SimplicialMap E L) :
    p.simplicialHsecatENat ≤ p.simplicialSecatENat :=
  le_iInf₂ fun _ hn ↦ simplicialHsecatENat_le_iff.mpr hn.hasHsecatCover

/-- Strict sectional category does not increase when factoring out a right factor. -/
theorem simplicialSecatENat_le_comp_right [DecidableEq γ] {E' : PreAbstractSimplicialComplex γ}
    (p : SimplicialMap E L) (q : SimplicialMap E' E) :
    p.simplicialSecatENat ≤ (p.comp q).simplicialSecatENat :=
  le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hsec⟩ ↦
    simplicialSecatENat_le_iff.mpr ⟨Ω, hΩ, hcov, fun i ↦ (hsec i).of_comp_right⟩

/-- Homotopy sectional category does not increase when factoring out a right factor. -/
theorem simplicialHsecatENat_le_comp_right [DecidableEq γ] {E' : PreAbstractSimplicialComplex γ}
    (p : SimplicialMap E L) (q : SimplicialMap E' E) :
    p.simplicialHsecatENat ≤ (p.comp q).simplicialHsecatENat :=
  le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hsec⟩ ↦
    simplicialHsecatENat_le_iff.mpr ⟨Ω, hΩ, hcov, fun i ↦ (hsec i).of_comp_right⟩

/-- Homotopy sectional category depends only on the contiguity class of the map. -/
theorem simplicialHsecatENat_eq_of_sameContiguityClass {p p' : SimplicialMap E L}
    (h : SameContiguityClass p p') : p.simplicialHsecatENat = p'.simplicialHsecatENat :=
  le_antisymm
    (le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hsec⟩ ↦ simplicialHsecatENat_le_iff.mpr
      ⟨Ω, hΩ, hcov, fun i ↦ (hsec i).of_sameContiguityClass h.symm⟩)
    (le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hsec⟩ ↦ simplicialHsecatENat_le_iff.mpr
      ⟨Ω, hΩ, hcov, fun i ↦ (hsec i).of_sameContiguityClass h⟩)

/-- Every strong homotopy equivalence has homotopy sectional category `0`. -/
theorem simplicialHsecatENat_eq_zero_of_isStrongHomotopyEquiv {p : SimplicialMap E L}
    (hp : IsStrongHomotopyEquiv p) : p.simplicialHsecatENat = 0 := by
  obtain ⟨g, _, hpg⟩ := hp
  exact simplicialHsecatENat_eq_zero_iff.mpr (Or.inr ⟨g, by rwa [inclusion_eq_id]⟩)

private theorem simplicialHsecatENat_le_of_homotopySquare [DecidableEq γ] [DecidableEq δ]
    {E' : PreAbstractSimplicialComplex γ} {L' : PreAbstractSimplicialComplex δ}
    {p : SimplicialMap E L} {p' : SimplicialMap E' L'}
    {eE' : SimplicialMap E' E} {eL : SimplicialMap L L'} {eL' : SimplicialMap L' L}
    (heL : SameContiguityClass (eL'.comp eL) (id L))
    (hsq : SameContiguityClass (eL.comp (p.comp eE')) p') :
    p.simplicialHsecatENat ≤ p'.simplicialHsecatENat := by
  refine le_iInf₂ fun _ ⟨Ω', hΩ', hcov', hsec'⟩ ↦ simplicialHsecatENat_le_iff.mpr ?_
  refine ⟨fun i ↦ L ⊓ (Ω' i).comap eL, fun _ ↦ inf_le_left, fun σ hσ ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hcov' (σ.image eL) (eL.map_face hσ); exact ⟨i, hσ, hi⟩
  · by_cases hbot : L ⊓ (Ω' i).comap eL = ⊥
    · exact Or.inl hbot
    · obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hbot
      have hΩ'ne : Ω' i ≠ ⊥ :=
        vertices_nonempty_iff.mp ⟨eL v₀, map_mem_vertices_of_mem_inf_comap hv₀⟩
      obtain ⟨s', hs'⟩ := (hasHomotopySectionOn_iff_of_ne_bot (hΩ' i) hΩ'ne).mp (hsec' i)
      let fi : SimplicialMap (L ⊓ (Ω' i).comap eL) (Ω' i) :=
        (comapMap (Ω' i) eL).domainRestrict inf_le_right
      have hfi : (inclusion (hΩ' i)).comp fi = eL.comp (inclusion inf_le_left) :=
        DFunLike.ext _ _ fun _ ↦ by simp [fi]
      refine Or.inr ⟨eE'.comp (s'.comp fi),
        ((show SameContiguityClass (p.comp (eE'.comp (s'.comp fi)))
            (eL'.comp ((eL.comp (p.comp eE')).comp (s'.comp fi))) by
          simpa [comp_assoc] using heL.symm.comp_right (p.comp (eE'.comp (s'.comp fi)))).trans
        (by simpa [comp_assoc] using (hsq.comp_right (s'.comp fi)).comp_left eL')).trans
        ((show SameContiguityClass (eL'.comp ((p'.comp s').comp fi))
            ((eL'.comp eL).comp (inclusion (inf_le_left : L ⊓ (Ω' i).comap eL ≤ L))) by
          simpa [comp_assoc, hfi] using (hs'.comp_right fi).comp_left eL').trans
        (by simpa using heL.comp_right (inclusion (inf_le_left : L ⊓ (Ω' i).comap eL ≤ L))))⟩

/-- Homotopy simplicial sectional category is invariant under strong homotopy equivalences making
the square commute up to contiguity. -/
theorem simplicialHsecatENat_eq_of_isStrongHomotopyEquiv [DecidableEq γ] [DecidableEq δ]
    {E' : PreAbstractSimplicialComplex γ} {L' : PreAbstractSimplicialComplex δ}
    {p : SimplicialMap E L} {p' : SimplicialMap E' L'}
    {eE : SimplicialMap E E'} {eL : SimplicialMap L L'}
    (heE : IsStrongHomotopyEquiv eE) (heL : IsStrongHomotopyEquiv eL)
    (hcomm : SameContiguityClass (eL.comp p) (p'.comp eE)) :
    p.simplicialHsecatENat = p'.simplicialHsecatENat := by
  obtain ⟨eE', _, heE'₂⟩ := heE; obtain ⟨eL', heL'₁, heL'₂⟩ := heL
  exact le_antisymm
    (simplicialHsecatENat_le_of_homotopySquare heL'₁ <|
      (show SameContiguityClass (eL.comp (p.comp eE')) (p'.comp (eE.comp eE')) by
        simpa [comp_assoc] using hcomm.comp_right eE').trans (by simpa using heE'₂.comp_left p'))
    (simplicialHsecatENat_le_of_homotopySquare heL'₂ <|
      (show SameContiguityClass (eL'.comp (p'.comp eE)) ((eL'.comp eL).comp p) by
        simpa [comp_assoc] using hcomm.symm.comp_left eL').trans
        (by simpa using heL'₁.comp_right p))

/-- Strict simplicial sectional category does not increase under categorical pullback. -/
theorem simplicialSecatENat_pullbackFst_le [DecidableEq γ]
    {K' : PreAbstractSimplicialComplex γ} (f : SimplicialMap K' L) (p : SimplicialMap E L) :
    (pullbackFst f p).simplicialSecatENat ≤ p.simplicialSecatENat := by
  refine le_iInf₂ fun _ ⟨Ω, hΩ, hcov, hsec⟩ ↦ simplicialSecatENat_le_iff.mpr ?_
  refine ⟨fun i ↦ K' ⊓ (Ω i).comap f, fun _ ↦ inf_le_left, fun σ hσ ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hcov (σ.image f) (f.map_face hσ); exact ⟨i, hσ, hi⟩
  · by_cases hbot : K' ⊓ (Ω i).comap f = ⊥
    · exact Or.inl hbot
    · obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hbot
      have hfv₀ : f v₀ ∈ (Ω i).vertices := map_mem_vertices_of_mem_inf_comap hv₀
      have hΩne : Ω i ≠ ⊥ := vertices_nonempty_iff.mp ⟨f v₀, hfv₀⟩
      obtain ⟨s, hs⟩ := (hasStrictSectionOn_iff_of_ne_bot (hΩ i) hΩne).mp (hsec i)
      let g₁ : SimplicialMap (K' ⊓ (Ω i).comap f) K' := inclusion inf_le_left
      let fi : SimplicialMap (K' ⊓ (Ω i).comap f) (Ω i) :=
        (comapMap (Ω i) f).domainRestrict inf_le_right
      let g₂ : SimplicialMap (K' ⊓ (Ω i).comap f) E := s.comp fi
      have heq : Set.EqOn (f ∘ g₁) (p ∘ g₂) (K' ⊓ (Ω i).comap f).vertices := fun x hx ↦ by
        simpa [g₁, g₂, fi] using (hs (map_mem_vertices_of_mem_inf_comap hx)).symm
      have hne : Nonempty {q : γ × α // f q.1 = p q.2} :=
        ⟨⟨(v₀, s (f v₀)), by simpa using (hs hfv₀).symm⟩⟩
      exact Or.inr ⟨pullbackLiftOn f p g₁ g₂ heq hne,
        eqOn_pullbackFst_comp_pullbackLiftOn f p g₁ g₂ heq hne⟩

end SectionalCategory

end SimplicialMap

/-! ### Discrete topological complexity `TC(K)` -/

section DiscreteTC

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- A subcomplex `Ω ≤ K.categoricalProd K` is a **Farber subcomplex** when the diagonal map
`SimplicialMap.diag K` admits a homotopy section on `Ω`. -/
def IsFarberSubcomplex (K : PreAbstractSimplicialComplex α)
    (Ω : PreAbstractSimplicialComplex (α × α)) : Prop :=
  ∃ hΩ : Ω ≤ K.categoricalProd K, (SimplicialMap.diag K).HasHomotopySectionOn hΩ

theorem isFarberSubcomplex_iff_hasHomotopySectionOn_diag
    {Ω : PreAbstractSimplicialComplex (α × α)} :
    K.IsFarberSubcomplex Ω ↔
      ∃ hΩ : Ω ≤ K.categoricalProd K, (SimplicialMap.diag K).HasHomotopySectionOn hΩ := Iff.rfl

/-- A subcomplex `Ω ≤ K.categoricalProd K` is a Farber subcomplex iff the two restricted
projections `fst|_Ω` and `snd|_Ω` lie in the same contiguity class. -/
theorem isFarberSubcomplex_iff_fst_snd_sameContiguityClass
    {Ω : PreAbstractSimplicialComplex (α × α)} :
    K.IsFarberSubcomplex Ω ↔
      ∃ hΩ : Ω ≤ K.categoricalProd K,
        SameContiguityClass ((SimplicialMap.fst K K).domainRestrict hΩ)
          ((SimplicialMap.snd K K).domainRestrict hΩ) := by
  constructor
  · rintro ⟨hΩ, rfl | ⟨s, hs⟩⟩
    · exact ⟨hΩ, .of_eqOn fun _ hx ↦ False.elim hx⟩
    · exact ⟨hΩ, (show SameContiguityClass s ((SimplicialMap.fst K K).domainRestrict hΩ) by
        simpa [← SimplicialMap.comp_assoc, comp_inclusion_eq_domainRestrict] using
          hs.comp_left (SimplicialMap.fst K K)).symm.trans (by
        simpa [← SimplicialMap.comp_assoc, comp_inclusion_eq_domainRestrict] using
          hs.comp_left (SimplicialMap.snd K K))⟩
  · rintro ⟨hΩ, hfs⟩
    refine ⟨hΩ, Or.inr ⟨(SimplicialMap.fst K K).domainRestrict hΩ,
      sameContiguityClass_to_categoricalProd_iff.mpr ⟨?_, ?_⟩⟩⟩
    · rw [show (SimplicialMap.fst K K).comp
          ((SimplicialMap.diag K).comp ((SimplicialMap.fst K K).domainRestrict hΩ)) =
          (SimplicialMap.fst K K).comp (SimplicialMap.inclusion hΩ) from
        DFunLike.ext _ _ fun _ ↦ by simp]; exact .refl _
    · rw [show (SimplicialMap.snd K K).comp
          ((SimplicialMap.diag K).comp ((SimplicialMap.fst K K).domainRestrict hΩ)) =
          (SimplicialMap.fst K K).domainRestrict hΩ from DFunLike.ext _ _ fun _ ↦ by simp,
        comp_inclusion_eq_domainRestrict]; exact hfs

theorem IsFarberSubcomplex.le {Ω : PreAbstractSimplicialComplex (α × α)}
    (h : K.IsFarberSubcomplex Ω) : Ω ≤ K.categoricalProd K := h.1

@[simp] theorem isFarberSubcomplex_bot (K : PreAbstractSimplicialComplex α) :
    K.IsFarberSubcomplex ⊥ := ⟨bot_le, Or.inl rfl⟩

/-- Any subcomplex of a Farber subcomplex is a Farber subcomplex. -/
theorem IsFarberSubcomplex.mono {Ω Ω' : PreAbstractSimplicialComplex (α × α)}
    (h : K.IsFarberSubcomplex Ω) (hsub : Ω' ≤ Ω) : K.IsFarberSubcomplex Ω' :=
  ⟨hsub.trans h.1, h.2.mono hsub⟩

/-- A complex `K` admits a **discrete topological complexity cover** of size `n + 1` when
`K.categoricalProd K` is covered by `n + 1` Farber subcomplexes. -/
def HasDiscreteTCCover (K : PreAbstractSimplicialComplex α) (n : ℕ) : Prop :=
  (SimplicialMap.diag K).HasHsecatCover n

theorem hasDiscreteTCCover_def {n : ℕ} :
    K.HasDiscreteTCCover n ↔ (SimplicialMap.diag K).HasHsecatCover n := Iff.rfl

theorem hasDiscreteTCCover_iff {n : ℕ} :
    K.HasDiscreteTCCover n ↔
      ∃ Ω : Fin (n + 1) → PreAbstractSimplicialComplex (α × α),
        (∀ σ ∈ K.categoricalProd K, ∃ i, σ ∈ Ω i) ∧ ∀ i, K.IsFarberSubcomplex (Ω i) :=
  ⟨fun ⟨Ω, hΩ, hcov, hsec⟩ ↦ ⟨Ω, hcov, fun i ↦ ⟨hΩ i, hsec i⟩⟩,
    fun ⟨Ω, hcov, hfarb⟩ ↦ ⟨Ω, fun i ↦ (hfarb i).1, hcov, fun i ↦ (hfarb i).2⟩⟩

theorem HasDiscreteTCCover.mono {m n : ℕ} (hmn : m ≤ n) (h : K.HasDiscreteTCCover m) :
    K.HasDiscreteTCCover n := SimplicialMap.HasHsecatCover.mono hmn h

/-- The normalized **discrete topological complexity** `TC(K) ∈ ℕ∞`, defined as the homotopy
sectional category of the diagonal map `SimplicialMap.diag K`. -/
noncomputable def discreteTCENat (K : PreAbstractSimplicialComplex α) : ℕ∞ :=
  (SimplicialMap.diag K).simplicialHsecatENat

theorem discreteTCENat_def (K : PreAbstractSimplicialComplex α) :
    K.discreteTCENat = (SimplicialMap.diag K).simplicialHsecatENat := rfl

theorem discreteTCENat_le_iff {n : ℕ} :
    K.discreteTCENat ≤ (n : ℕ∞) ↔ K.HasDiscreteTCCover n :=
  SimplicialMap.simplicialHsecatENat_le_iff

theorem discreteTCENat_eq_top_iff :
    K.discreteTCENat = ⊤ ↔ ∀ n, ¬ K.HasDiscreteTCCover n :=
  SimplicialMap.simplicialHsecatENat_eq_top_iff

@[simp] theorem discreteTCENat_bot : (⊥ : PreAbstractSimplicialComplex α).discreteTCENat = 0 :=
  SimplicialMap.simplicialHsecatENat_eq_zero_iff.mpr <|
    Or.inl (categoricalProd_bot_left (⊥ : PreAbstractSimplicialComplex α))

/-- A nonempty complex has discrete topological complexity `0` iff it is strongly collapsible. -/
theorem discreteTCENat_eq_zero_iff (hK : K.vertices.Nonempty) :
    K.discreteTCENat = 0 ↔ K.IsStronglyCollapsible := by
  rw [discreteTCENat_def, SimplicialMap.simplicialHsecatENat_eq_zero_iff]
  have hfarb : (SimplicialMap.diag K).HasHomotopySectionOn le_rfl ↔
      K.IsFarberSubcomplex (K.categoricalProd K) := ⟨fun h ↦ ⟨le_rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
  rw [hfarb, isFarberSubcomplex_iff_fst_snd_sameContiguityClass]
  constructor
  · rintro ⟨_, hfs⟩
    obtain ⟨v₀, hv₀⟩ := hK
    let ι : SimplicialMap K (K.categoricalProd K) :=
      SimplicialMap.prodMk (SimplicialMap.id K) (SimplicialMap.const K K v₀ (mem_vertices.mp hv₀))
    refine ⟨v₀, hv₀, ?_⟩
    rw [show SimplicialMap.id K = ((SimplicialMap.fst K K).domainRestrict le_rfl).comp ι from
        DFunLike.ext _ _ fun _ ↦ by simp [ι],
      show SimplicialMap.const K K v₀ (mem_vertices.mp hv₀) =
          ((SimplicialMap.snd K K).domainRestrict le_rfl).comp ι from
        DFunLike.ext _ _ fun _ ↦ by simp [ι]]
    exact hfs.comp_right ι
  · rintro ⟨v, hv, hid⟩
    refine ⟨le_rfl, ?_⟩
    have h1 : SameContiguityClass ((SimplicialMap.fst K K).domainRestrict le_rfl)
        (SimplicialMap.const (K.categoricalProd K) K v (mem_vertices.mp hv)) := by
      simpa [← comp_inclusion_eq_domainRestrict, inclusion_eq_id, const_comp_eq_const] using
        hid.comp_right (SimplicialMap.fst K K)
    have h2 : SameContiguityClass ((SimplicialMap.snd K K).domainRestrict le_rfl)
        (SimplicialMap.const (K.categoricalProd K) K v (mem_vertices.mp hv)) := by
      simpa [← comp_inclusion_eq_domainRestrict, inclusion_eq_id, const_comp_eq_const] using
        hid.comp_right (SimplicialMap.snd K K)
    exact h1.trans h2.symm

/-- Discrete topological complexity is a strong homotopy invariant. -/
theorem discreteTCENat_eq_of_sameStrongHomotopyType (h : SameStrongHomotopyType K L) :
    K.discreteTCENat = L.discreteTCENat := by
  obtain ⟨f, hf⟩ := h
  have hcomm : (SimplicialMap.prodMap f f).comp (SimplicialMap.diag K) =
      (SimplicialMap.diag L).comp f := DFunLike.ext _ _ fun _ ↦ by simp
  exact SimplicialMap.simplicialHsecatENat_eq_of_isStrongHomotopyEquiv hf (hf.prodMap hf)
    (hcomm ▸ .refl _)

/-- Every disconnected nonempty complex has infinite discrete topological complexity. -/
theorem discreteTCENat_eq_top_of_not_isConnected (hne : K.vertices.Nonempty)
    (hdisc : ¬ K.IsConnected) : K.discreteTCENat = ⊤ := by
  rw [discreteTCENat_eq_top_iff]
  intro _ hcov
  obtain ⟨Ω, hcovΩ, hfarb⟩ := hasDiscreteTCCover_iff.mp hcov
  have hex : ∃ u ∈ K.vertices, ∃ v ∈ K.vertices, ¬ Relation.ReflTransGen K.Adj u v := by
    by_contra hall; push Not at hall; exact hdisc ⟨hne, hall⟩
  obtain ⟨u, hu, v, hv, hpath⟩ := hex
  have huv : ({(u, v)} : Finset (α × α)) ∈ K.categoricalProd K := by
    simpa [mem_categoricalProd, mem_vertices] using ⟨hu, hv⟩
  obtain ⟨i, hi⟩ := hcovΩ {(u, v)} huv
  obtain ⟨_, hfs⟩ := isFarberSubcomplex_iff_fst_snd_sameContiguityClass.mp (hfarb i)
  have hle : simplex ({(u, v)} : Finset (α × α)) ≤ Ω i := simplex_le_iff.mpr fun _ ↦ hi
  have hconst : SameContiguityClass
      (SimplicialMap.const (simplex ({(u, v)} : Finset (α × α))) K u (mem_vertices.mp hu))
      (SimplicialMap.const (simplex ({(u, v)} : Finset (α × α))) K v (mem_vertices.mp hv)) := by
    refine (hfs.domainRestrict hle).congr_eqOn (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · rw [mem_vertices, singleton_mem_simplex, Finset.mem_singleton] at hp; subst hp; simp
    · rw [mem_vertices, singleton_mem_simplex, Finset.mem_singleton] at hp; subst hp; simp
  exact hpath ((sameContiguityClass_const_iff ⟨(u, v), by simp [mem_vertices]⟩ hu hv).mp hconst)

end DiscreteTC

/-! ### Simplicial Lusternik--Schnirelmann category `scat(K)` -/

section LSCat

variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}

/-- A subcomplex `Ω ≤ K` is **categorical in `K`** when either `Ω = ⊥` or the inclusion `Ω ≤ K`
lies in the contiguity class of a constant map into `K`. -/
def IsCategoricalSubcomplex (K : PreAbstractSimplicialComplex α)
    (Ω : PreAbstractSimplicialComplex α) : Prop :=
  ∃ hΩ : Ω ≤ K, Ω = ⊥ ∨
    ∃ (v : α) (hv : v ∈ K.vertices),
      SameContiguityClass (SimplicialMap.inclusion hΩ)
        (SimplicialMap.const Ω K v (mem_vertices.mp hv))

theorem isCategoricalSubcomplex_iff {Ω : PreAbstractSimplicialComplex α} :
    K.IsCategoricalSubcomplex Ω ↔
      ∃ hΩ : Ω ≤ K, Ω = ⊥ ∨
        ∃ (v : α) (hv : v ∈ K.vertices),
          SameContiguityClass (SimplicialMap.inclusion hΩ)
            (SimplicialMap.const Ω K v (mem_vertices.mp hv)) := Iff.rfl

theorem isCategoricalSubcomplex_iff_of_ne_bot {Ω : PreAbstractSimplicialComplex α}
    (hne : Ω ≠ ⊥) :
    K.IsCategoricalSubcomplex Ω ↔
      ∃ (hΩ : Ω ≤ K) (v : α) (hv : v ∈ K.vertices),
        SameContiguityClass (SimplicialMap.inclusion hΩ)
          (SimplicialMap.const Ω K v (mem_vertices.mp hv)) := by
  simp [isCategoricalSubcomplex_iff, hne]

theorem IsCategoricalSubcomplex.le {Ω : PreAbstractSimplicialComplex α}
    (h : K.IsCategoricalSubcomplex Ω) : Ω ≤ K := h.1

@[simp] theorem isCategoricalSubcomplex_bot (K : PreAbstractSimplicialComplex α) :
    K.IsCategoricalSubcomplex ⊥ := ⟨bot_le, Or.inl rfl⟩

/-- Any subcomplex of a categorical subcomplex is categorical. -/
theorem IsCategoricalSubcomplex.mono {Ω Ω' : PreAbstractSimplicialComplex α}
    (h : K.IsCategoricalSubcomplex Ω) (hsub : Ω' ≤ Ω) : K.IsCategoricalSubcomplex Ω' := by
  rcases h with ⟨hΩ, rfl | ⟨v, hv, hcc⟩⟩
  · exact (le_bot_iff.mp hsub) ▸ isCategoricalSubcomplex_bot K
  · refine ⟨hsub.trans hΩ, Or.inr ⟨v, hv, ?_⟩⟩
    rw [show SimplicialMap.inclusion (hsub.trans hΩ) =
          (SimplicialMap.inclusion hΩ).domainRestrict hsub from DFunLike.ext _ _ fun _ ↦ by simp,
      show SimplicialMap.const Ω' K v (mem_vertices.mp hv) =
          (SimplicialMap.const Ω K v (mem_vertices.mp hv)).domainRestrict hsub from
        DFunLike.ext _ _ fun _ ↦ by simp]
    exact hcc.domainRestrict hsub

/-- Every strongly collapsible subcomplex of `K` is categorical in `K`. -/
theorem isCategoricalSubcomplex_of_isStronglyCollapsible {Ω : PreAbstractSimplicialComplex α}
    (hΩ : Ω ≤ K) (h : Ω.IsStronglyCollapsible) : K.IsCategoricalSubcomplex Ω := by
  obtain ⟨v, hv, hid⟩ := h
  refine ⟨hΩ, Or.inr ⟨v, vertices_mono hΩ hv, ?_⟩⟩
  rw [show SimplicialMap.inclusion hΩ = (SimplicialMap.id Ω).codomainExtend hΩ from
      DFunLike.ext _ _ fun _ ↦ by simp,
    show SimplicialMap.const Ω K v (mem_vertices.mp (vertices_mono hΩ hv)) =
        (SimplicialMap.const Ω Ω v (mem_vertices.mp hv)).codomainExtend hΩ from
      DFunLike.ext _ _ fun _ ↦ by simp]
  exact hid.codomainExtend hΩ

/-- Every cone subcomplex of `K` is categorical in `K`. -/
theorem isCategoricalSubcomplex_of_isCone {Ω : PreAbstractSimplicialComplex α} {v : α}
    (hΩ : Ω ≤ K) (h : Ω.IsCone v) : K.IsCategoricalSubcomplex Ω :=
  isCategoricalSubcomplex_of_isStronglyCollapsible hΩ h.isStronglyCollapsible

/-- Every face `σ ∈ K` spans a categorical simplex subcomplex `simplex σ ≤ K`. -/
theorem isCategoricalSubcomplex_of_mem_faces {σ : Finset α} (hσ : σ ∈ K) :
    K.IsCategoricalSubcomplex (simplex σ) := by
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  exact isCategoricalSubcomplex_of_isCone (simplex_le_iff.mpr fun _ ↦ hσ) (isCone_simplex hv)

/-- A complex `K` admits a **simplicial Lusternik--Schnirelmann cover** of size `n + 1` when `K` is
covered by `n + 1` categorical subcomplexes. -/
def HasLSCatCover (K : PreAbstractSimplicialComplex α) (n : ℕ) : Prop :=
  ∃ Ω : Fin (n + 1) → PreAbstractSimplicialComplex α,
    (∀ σ ∈ K, ∃ i, σ ∈ Ω i) ∧ ∀ i, K.IsCategoricalSubcomplex (Ω i)

theorem hasLSCatCover_iff {n : ℕ} :
    K.HasLSCatCover n ↔
      ∃ Ω : Fin (n + 1) → PreAbstractSimplicialComplex α,
        (∀ σ ∈ K, ∃ i, σ ∈ Ω i) ∧ ∀ i, K.IsCategoricalSubcomplex (Ω i) := Iff.rfl

/-- Simplicial Lusternik--Schnirelmann covers are monotone in the cover bound. -/
theorem HasLSCatCover.mono {m n : ℕ} (hmn : m ≤ n) (h : K.HasLSCatCover m) :
    K.HasLSCatCover n := exists_cover_mono hmn h

/-- The normalized **simplicial Lusternik--Schnirelmann category** `scat(K) ∈ ℕ∞`, defined as the
smallest `n` such that `K` can be covered by `n + 1` categorical subcomplexes (or `⊤` if no finite
cover exists). -/
noncomputable def simplicialLSCatENat (K : PreAbstractSimplicialComplex α) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : K.HasLSCatCover n), (n : ℕ∞)

theorem simplicialLSCatENat_def (K : PreAbstractSimplicialComplex α) :
    K.simplicialLSCatENat = ⨅ (n : ℕ) (_ : K.HasLSCatCover n), (n : ℕ∞) := rfl

theorem simplicialLSCatENat_le_iff {n : ℕ} :
    K.simplicialLSCatENat ≤ (n : ℕ∞) ↔ K.HasLSCatCover n :=
  iInf_natCast_le_natCast_iff fun _ _ hmn ↦ HasLSCatCover.mono hmn

theorem simplicialLSCatENat_eq_top_iff :
    K.simplicialLSCatENat = ⊤ ↔ ∀ n, ¬ K.HasLSCatCover n := iInf_natCast_eq_top_iff

@[simp] theorem simplicialLSCatENat_bot :
    (⊥ : PreAbstractSimplicialComplex α).simplicialLSCatENat = 0 := by
  rw [simplicialLSCatENat_def, iInf_natCast_eq_zero_iff]
  exact ⟨fun _ ↦ ⊥, fun _ hσ ↦ False.elim hσ, fun _ ↦ isCategoricalSubcomplex_bot ⊥⟩

/-- A nonempty complex has simplicial Lusternik--Schnirelmann category `0` iff it is strongly
collapsible. -/
theorem simplicialLSCatENat_eq_zero_iff (hK : K.vertices.Nonempty) :
    K.simplicialLSCatENat = 0 ↔ K.IsStronglyCollapsible := by
  rw [simplicialLSCatENat_def, iInf_natCast_eq_zero_iff]
  have hne : K ≠ ⊥ := vertices_nonempty_iff.mp hK
  constructor
  · rintro ⟨Ω, hcov, hcat⟩
    have heq : Ω 0 = K := cover_zero_eq_self (hcat 0).le hcov
    obtain ⟨hKK, v, hv, hcc⟩ := (isCategoricalSubcomplex_iff_of_ne_bot hne).mp (heq ▸ hcat 0)
    rw [inclusion_eq_id hKK] at hcc
    exact ⟨v, hv, hcc⟩
  · intro hsc
    exact ⟨fun _ ↦ K, fun _ hσ ↦ ⟨0, hσ⟩,
      fun _ ↦ isCategoricalSubcomplex_of_isStronglyCollapsible le_rfl hsc⟩

private theorem simplicialLSCatENat_le_of_sameStrongHomotopyType
    (h : SameStrongHomotopyType K L) : K.simplicialLSCatENat ≤ L.simplicialLSCatENat := by
  obtain ⟨f, g, hgf, _⟩ := h
  refine le_iInf₂ fun _ ⟨Ω', hcov', hcat'⟩ ↦ simplicialLSCatENat_le_iff.mpr ?_
  refine ⟨fun i ↦ K ⊓ (Ω' i).comap f, fun σ hσ ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hcov' (σ.image f) (f.map_face hσ); exact ⟨i, hσ, hi⟩
  · dsimp only
    by_cases hbot : K ⊓ (Ω' i).comap f = ⊥
    · rw [hbot]; exact isCategoricalSubcomplex_bot K
    · obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hbot
      have hΩ'ne : Ω' i ≠ ⊥ :=
        vertices_nonempty_iff.mp ⟨f v₀, map_mem_vertices_of_mem_inf_comap hv₀⟩
      obtain ⟨hΩ'i, w, hw, hcc⟩ := (isCategoricalSubcomplex_iff_of_ne_bot hΩ'ne).mp (hcat' i)
      let fi : SimplicialMap (K ⊓ (Ω' i).comap f) (Ω' i) :=
        (SimplicialMap.comapMap (Ω' i) f).domainRestrict inf_le_right
      have hgw : g w ∈ K.vertices := g.map_mem_vertices hw
      refine ⟨inf_le_left, Or.inr ⟨g w, hgw, ?_⟩⟩
      have h1 : SameContiguityClass
          (SimplicialMap.inclusion (inf_le_left : K ⊓ (Ω' i).comap f ≤ K))
          (g.comp (f.comp (SimplicialMap.inclusion (inf_le_left : K ⊓ (Ω' i).comap f ≤ K)))) := by
        simpa [SimplicialMap.comp_assoc] using
          hgf.symm.comp_right (SimplicialMap.inclusion (inf_le_left : K ⊓ (Ω' i).comap f ≤ K))
      have hfi : (SimplicialMap.inclusion hΩ'i).comp fi =
          f.comp (SimplicialMap.inclusion (inf_le_left : K ⊓ (Ω' i).comap f ≤ K)) :=
        DFunLike.ext _ _ fun _ ↦ by simp [fi]
      have h2 : SameContiguityClass
          (g.comp (f.comp (SimplicialMap.inclusion (inf_le_left : K ⊓ (Ω' i).comap f ≤ K))))
          (SimplicialMap.const (K ⊓ (Ω' i).comap f) K (g w) (mem_vertices.mp hgw)) := by
        rw [← hfi, ← comp_const_eq_const g w (mem_vertices.mp hw) (mem_vertices.mp hgw),
          ← const_comp_eq_const fi w (mem_vertices.mp hw)]
        exact (hcc.comp_right fi).comp_left g
      exact h1.trans h2

/-- Simplicial Lusternik--Schnirelmann category is a strong homotopy invariant. -/
theorem simplicialLSCatENat_eq_of_sameStrongHomotopyType (h : SameStrongHomotopyType K L) :
    K.simplicialLSCatENat = L.simplicialLSCatENat :=
  le_antisymm (simplicialLSCatENat_le_of_sameStrongHomotopyType h)
    (simplicialLSCatENat_le_of_sameStrongHomotopyType h.symm)

/-- Simplicial Lusternik--Schnirelmann category is bounded above by discrete topological
complexity: `scat(K) ≤ TC(K)`. -/
theorem simplicialLSCatENat_le_discreteTCENat (K : PreAbstractSimplicialComplex α) :
    K.simplicialLSCatENat ≤ K.discreteTCENat := by
  by_cases hbot : K = ⊥
  · simp [hbot]
  · obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hbot
    let ι : SimplicialMap K (K.categoricalProd K) :=
      SimplicialMap.prodMk (SimplicialMap.id K) (SimplicialMap.const K K v₀ (mem_vertices.mp hv₀))
    refine le_iInf₂ fun _ hcov ↦ simplicialLSCatENat_le_iff.mpr ?_
    obtain ⟨Ω, hcovΩ, hfarb⟩ := hasDiscreteTCCover_iff.mp hcov
    refine ⟨fun i ↦ K ⊓ (Ω i).comap ι, fun σ hσ ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hcovΩ (σ.image ι) (ι.map_face hσ); exact ⟨i, hσ, hi⟩
    · obtain ⟨hΩi, hfs⟩ := isFarberSubcomplex_iff_fst_snd_sameContiguityClass.mp (hfarb i)
      let ιi : SimplicialMap (K ⊓ (Ω i).comap ι) (Ω i) :=
        (SimplicialMap.comapMap (Ω i) ι).domainRestrict inf_le_right
      refine ⟨inf_le_left, Or.inr ⟨v₀, hv₀, ?_⟩⟩
      rw [show SimplicialMap.inclusion (inf_le_left : K ⊓ (Ω i).comap ι ≤ K) =
            ((SimplicialMap.fst K K).domainRestrict hΩi).comp ιi from DFunLike.ext _ _ fun _ ↦ by
          rw [SimplicialMap.inclusion_apply, SimplicialMap.comp_apply,
            SimplicialMap.coe_domainRestrict, SimplicialMap.coe_domainRestrict,
            SimplicialMap.comapMap_apply]; simp [ι],
        show SimplicialMap.const (K ⊓ (Ω i).comap ι) K v₀ (mem_vertices.mp hv₀) =
            ((SimplicialMap.snd K K).domainRestrict hΩi).comp ιi from DFunLike.ext _ _ fun _ ↦ by
          rw [SimplicialMap.const_apply, SimplicialMap.comp_apply,
            SimplicialMap.coe_domainRestrict, SimplicialMap.coe_domainRestrict,
            SimplicialMap.comapMap_apply]; simp [ι]]
      exact hfs.comp_right ιi

/-- When `K` is connected, every categorical subcomplex of `K.categoricalProd K` is a Farber
subcomplex of `K`. -/
theorem IsCategoricalSubcomplex.isFarberSubcomplex_of_isConnected
    {Ω : PreAbstractSimplicialComplex (α × α)}
    (hK : K.IsConnected) (hΩ : (K.categoricalProd K).IsCategoricalSubcomplex Ω) :
    K.IsFarberSubcomplex Ω := by
  rcases hΩ with ⟨hle, rfl | ⟨w, hw, hcc⟩⟩
  · exact isFarberSubcomplex_bot K
  · have hw' : w.1 ∈ K.vertices ∧ w.2 ∈ K.vertices := by rwa [vertices_categoricalProd] at hw
    rw [isFarberSubcomplex_iff_fst_snd_sameContiguityClass]
    have h1 : SameContiguityClass ((SimplicialMap.fst K K).domainRestrict hle)
        (SimplicialMap.const Ω K w.1 (mem_vertices.mp hw'.1)) := by
      simpa [comp_inclusion_eq_domainRestrict,
        comp_const_eq_const (SimplicialMap.fst K K) w (mem_vertices.mp hw)
          (mem_vertices.mp hw'.1)] using hcc.comp_left (SimplicialMap.fst K K)
    have h2 : SameContiguityClass ((SimplicialMap.snd K K).domainRestrict hle)
        (SimplicialMap.const Ω K w.2 (mem_vertices.mp hw'.2)) := by
      simpa [comp_inclusion_eq_domainRestrict,
        comp_const_eq_const (SimplicialMap.snd K K) w (mem_vertices.mp hw)
          (mem_vertices.mp hw'.2)] using hcc.comp_left (SimplicialMap.snd K K)
    exact ⟨hle, h1.trans ((SameContiguityClass.const_of_isConnected hK hw'.1 hw'.2).trans h2.symm)⟩

/-- For any connected complex `K`, discrete topological complexity is bounded above by the
simplicial Lusternik--Schnirelmann category of its categorical square: `TC(K) ≤ scat(K ∏ K)`. -/
theorem discreteTCENat_le_simplicialLSCatENat_prod (hK : K.IsConnected) :
    K.discreteTCENat ≤ (K.categoricalProd K).simplicialLSCatENat :=
  le_iInf₂ fun _ ⟨Ω, hcov, hcat⟩ ↦
    discreteTCENat_le_iff.mpr <| hasDiscreteTCCover_iff.mpr
      ⟨Ω, hcov, fun i ↦ (hcat i).isFarberSubcomplex_of_isConnected hK⟩

/-- Every finite complex admits a finite simplicial Lusternik--Schnirelmann cover. -/
theorem IsFinite.exists_hasLSCatCover (hK : K.IsFinite) : ∃ n, K.HasLSCatCover n := by
  by_cases hbot : K = ⊥
  · exact ⟨0, hbot ▸ simplicialLSCatENat_le_iff.mp (by simp)⟩
  · obtain ⟨v₀, hv₀⟩ := vertices_nonempty_iff.mpr hbot
    have hfin : K.faces.Finite := isFinite_iff_faces_finite.mp hK
    let F : Finset (Finset α) := hfin.toFinset
    have hpos : 0 < F.card := Finset.card_pos.mpr ⟨{v₀}, hfin.mem_toFinset.mpr hv₀⟩
    have hcard : F.card - 1 + 1 = F.card := Nat.sub_add_cancel hpos
    let e : Fin (F.card - 1 + 1) → F := fun i ↦ F.equivFin.symm (Fin.cast hcard i)
    refine ⟨F.card - 1, fun i ↦ simplex (e i).val, fun σ hσ ↦ ?_, fun i ↦ ?_⟩
    · refine ⟨Fin.cast hcard.symm (F.equivFin ⟨σ, hfin.mem_toFinset.mpr hσ⟩), ?_⟩
      simpa [e] using self_mem_simplex.mpr (K.isRelLowerSet_faces hσ).1
    · exact isCategoricalSubcomplex_of_mem_faces (hfin.mem_toFinset.mp (e i).property)

/-- Every finite complex has finite simplicial Lusternik--Schnirelmann category. -/
theorem IsFinite.simplicialLSCatENat_lt_top (hK : K.IsFinite) : K.simplicialLSCatENat < ⊤ := by
  obtain ⟨n, hn⟩ := hK.exists_hasLSCatCover
  exact lt_of_le_of_lt (simplicialLSCatENat_le_iff.mpr hn) (ENat.natCast_lt_top n)

/-- Every finite connected complex admits a finite discrete topological complexity cover. -/
theorem IsFinite.exists_hasDiscreteTCCover_of_isConnected (hK : K.IsFinite)
    (hconn : K.IsConnected) : ∃ n, K.HasDiscreteTCCover n := by
  obtain ⟨n, hn⟩ := (hK.categoricalProd hK).exists_hasLSCatCover
  exact ⟨n, discreteTCENat_le_iff.mp
    ((discreteTCENat_le_simplicialLSCatENat_prod hconn).trans
      (simplicialLSCatENat_le_iff.mpr hn))⟩

/-- Every finite connected complex has finite discrete topological complexity. -/
theorem IsFinite.discreteTCENat_lt_top_of_isConnected (hK : K.IsFinite)
    (hconn : K.IsConnected) : K.discreteTCENat < ⊤ := by
  obtain ⟨n, hn⟩ := hK.exists_hasDiscreteTCCover_of_isConnected hconn
  exact lt_of_le_of_lt (discreteTCENat_le_iff.mpr hn) (ENat.natCast_lt_top n)

end LSCat

/-! ### Non-vacuity, separation witnesses, and explicit computations on `Fin 2` -/

section Witnesses

/-- The identity map on the standard `1`-simplex on `Fin 2` admits a strict section. -/
theorem hasStrictSectionOn_id_simplex_univ_fin_two :
    (SimplicialMap.id (simplex (Finset.univ : Finset (Fin 2)))).HasStrictSectionOn le_rfl :=
  Or.inr ⟨SimplicialMap.id _, fun _ _ ↦ by simp⟩

/-- The constant map at `0` on the standard `1`-simplex on `Fin 2` admits no strict section. -/
theorem not_hasStrictSectionOn_const_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    ¬ (SimplicialMap.const K K 0 (singleton_mem_simplex.mpr (Finset.mem_univ 0))).HasStrictSectionOn
        le_rfl := by
  intro K h
  have hne : K ≠ ⊥ := vertices_nonempty_iff.mp ⟨0, singleton_mem_simplex.mpr (Finset.mem_univ 0)⟩
  obtain ⟨_, hs⟩ := (SimplicialMap.hasStrictSectionOn_iff_of_ne_bot le_rfl hne).mp h
  have h01 : (0 : Fin 2) = 1 := by simpa using hs (singleton_mem_simplex.mpr (Finset.mem_univ 1))
  exact absurd h01 (by decide)

/-- The constant map at `0` on the standard `1`-simplex on `Fin 2` admits a homotopy section,
separating `HasHomotopySectionOn` from `HasStrictSectionOn`. -/
theorem hasHomotopySectionOn_const_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    (SimplicialMap.const K K 0 (singleton_mem_simplex.mpr (Finset.mem_univ 0))).HasHomotopySectionOn
      le_rfl := by
  intro K
  refine Or.inr ⟨SimplicialMap.id K, ?_⟩
  rw [inclusion_eq_id, SimplicialMap.comp_id]
  exact (SameContiguityClass.of_areContiguous
    (AreContiguous.of_isCone (isCone_simplex (Finset.mem_univ (0 : Fin 2)))
      (SimplicialMap.id K))).symm

/-- The constant map at `0` on the discrete two-point complex on `Fin 2` admits no homotopy
section. -/
theorem not_hasHomotopySectionOn_const_simplexBoundary_univ_fin_two :
    let D := simplexBoundary (Finset.univ : Finset (Fin 2))
    ¬ (SimplicialMap.const D D 0
        (singleton_mem_simplexBoundary_univ_fin_two 0)).HasHomotopySectionOn le_rfl := by
  intro D h
  have hne : D ≠ ⊥ := vertices_nonempty_iff.mp ⟨0, singleton_mem_simplexBoundary_univ_fin_two 0⟩
  obtain ⟨s, hs⟩ := (SimplicialMap.hasHomotopySectionOn_iff_of_ne_bot le_rfl hne).mp h
  rw [inclusion_eq_id, const_comp_eq_const] at hs
  exact not_isStronglyCollapsible_simplexBoundary_univ_fin_two
    ⟨0, singleton_mem_simplexBoundary_univ_fin_two 0, hs.symm⟩

/-- The constant map at `0` on the standard `1`-simplex on `Fin 2` has `hsecat = 0`. -/
theorem simplicialHsecatENat_const_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    (SimplicialMap.const K K 0
      (singleton_mem_simplex.mpr (Finset.mem_univ 0))).simplicialHsecatENat = 0 :=
  SimplicialMap.simplicialHsecatENat_eq_zero_iff.mpr hasHomotopySectionOn_const_simplex_univ_fin_two

/-- The constant map at `0` on the standard `1`-simplex on `Fin 2` has `secat = ⊤`. -/
theorem simplicialSecatENat_const_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    (SimplicialMap.const K K 0
      (singleton_mem_simplex.mpr (Finset.mem_univ 0))).simplicialSecatENat = ⊤ := by
  intro K
  rw [SimplicialMap.simplicialSecatENat_eq_top_iff]
  rintro _ ⟨Ω, hΩ, hcov, hsec⟩
  obtain ⟨i, hi⟩ := hcov {1} (singleton_mem_simplex.mpr (Finset.mem_univ 1))
  obtain ⟨_, hs⟩ := (SimplicialMap.hasStrictSectionOn_iff_of_ne_bot (hΩ i)
    (vertices_nonempty_iff.mp ⟨1, hi⟩)).mp (hsec i)
  exact absurd (show (0 : Fin 2) = 1 by simpa using hs hi) (by decide)

/-- The standard `1`-simplex on `Fin 2` is a categorical subcomplex of itself. -/
theorem isCategoricalSubcomplex_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    K.IsCategoricalSubcomplex K :=
  isCategoricalSubcomplex_of_isStronglyCollapsible le_rfl isStronglyCollapsible_simplex_univ_fin_two

/-- The discrete two-point complex on `Fin 2` is not categorical in itself. -/
theorem not_isCategoricalSubcomplex_simplexBoundary_univ_fin_two :
    let D := simplexBoundary (Finset.univ : Finset (Fin 2))
    ¬ D.IsCategoricalSubcomplex D := by
  intro D h
  have hne : D ≠ ⊥ := vertices_nonempty_iff.mp ⟨0, singleton_mem_simplexBoundary_univ_fin_two 0⟩
  obtain ⟨hDD, v, hv, hcc⟩ := (isCategoricalSubcomplex_iff_of_ne_bot hne).mp h
  rw [inclusion_eq_id hDD] at hcc
  exact not_isStronglyCollapsible_simplexBoundary_univ_fin_two ⟨v, hv, hcc⟩

/-- The full product of the standard `1`-simplex on `Fin 2` is a Farber subcomplex. -/
theorem isFarberSubcomplex_simplex_univ_fin_two :
    let K := simplex (Finset.univ : Finset (Fin 2))
    K.IsFarberSubcomplex (K.categoricalProd K) :=
  (isCategoricalSubcomplex_of_isStronglyCollapsible le_rfl
    (isStronglyCollapsible_simplex_univ_fin_two.categoricalProd
      isStronglyCollapsible_simplex_univ_fin_two)).isFarberSubcomplex_of_isConnected
    isConnected_simplex_univ_fin_two

/-- The full product of the discrete two-point complex on `Fin 2` is not a Farber subcomplex. -/
theorem not_isFarberSubcomplex_simplexBoundary_univ_fin_two :
    let D := simplexBoundary (Finset.univ : Finset (Fin 2))
    ¬ D.IsFarberSubcomplex (D.categoricalProd D) := by
  intro D ⟨_, h⟩
  exact not_isStronglyCollapsible_simplexBoundary_univ_fin_two
    ((discreteTCENat_eq_zero_iff ⟨0, singleton_mem_simplexBoundary_univ_fin_two 0⟩).mp
      (SimplicialMap.simplicialHsecatENat_eq_zero_iff.mpr h))

/-- The standard `1`-simplex on `Fin 2` has simplicial Lusternik--Schnirelmann category `0`. -/
theorem simplicialLSCatENat_simplex_univ_fin_two :
    (simplex (Finset.univ : Finset (Fin 2))).simplicialLSCatENat = 0 :=
  (simplicialLSCatENat_eq_zero_iff
    isConnected_simplex_univ_fin_two.vertices_nonempty).mpr
    isStronglyCollapsible_simplex_univ_fin_two

/-- The standard `1`-simplex on `Fin 2` has discrete topological complexity `0`. -/
theorem discreteTCENat_simplex_univ_fin_two :
    (simplex (Finset.univ : Finset (Fin 2))).discreteTCENat = 0 :=
  (discreteTCENat_eq_zero_iff
    isConnected_simplex_univ_fin_two.vertices_nonempty).mpr
    isStronglyCollapsible_simplex_univ_fin_two

/-- The discrete two-point complex on `Fin 2` has simplicial Lusternik--Schnirelmann category
`1`. -/
theorem simplicialLSCatENat_simplexBoundary_univ_fin_two :
    (simplexBoundary (Finset.univ : Finset (Fin 2))).simplicialLSCatENat = 1 := by
  have hle : (simplexBoundary (Finset.univ : Finset (Fin 2))).simplicialLSCatENat ≤ (1 : ℕ) :=
    simplicialLSCatENat_le_iff.mpr
      ⟨fun i : Fin 2 ↦ simplex ({i} : Finset (Fin 2)), fun σ hσ ↦ by
        rw [simplexBoundary_univ_fin_two,
          AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.AbstractSimplicialComplex.mem_bot] at hσ
        obtain ⟨v, rfl⟩ := hσ
        exact ⟨v, self_mem_simplex.mpr (Finset.singleton_nonempty v)⟩,
        fun i ↦ isCategoricalSubcomplex_of_mem_faces (singleton_mem_simplexBoundary_univ_fin_two i)⟩
  have hne0 : (simplexBoundary (Finset.univ : Finset (Fin 2))).simplicialLSCatENat ≠ 0 := fun h0 ↦
    not_isStronglyCollapsible_simplexBoundary_univ_fin_two
      ((simplicialLSCatENat_eq_zero_iff ⟨0, singleton_mem_simplexBoundary_univ_fin_two 0⟩).mp h0)
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (lt_of_le_of_lt hle (ENat.natCast_lt_top 1)).ne
  rw [← hk] at hle hne0 ⊢
  have : k = 1 := by
    have hk1 : k ≤ 1 := by exact_mod_cast hle
    have hk0 : k ≠ 0 := fun h0 ↦ hne0 (by simp [h0])
    omega
  simp [this]

/-- The discrete two-point complex on `Fin 2` has discrete topological complexity `⊤`. -/
theorem discreteTCENat_simplexBoundary_univ_fin_two :
    (simplexBoundary (Finset.univ : Finset (Fin 2))).discreteTCENat = ⊤ :=
  discreteTCENat_eq_top_of_not_isConnected
    ⟨0, singleton_mem_simplexBoundary_univ_fin_two 0⟩
    not_isConnected_simplexBoundary_univ_fin_two

end Witnesses

end PreAbstractSimplicialComplex
