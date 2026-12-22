module

public import PaperLib.Computability.Weihrauch.Multifunction
public import PaperLib.Computability.Weihrauch.Representation

/-!
# Realizers, Continuous Translations, and Admissible Representations

Given representations $\rho$ of $X$ and $\tau$ of $Y$, a partial multi-function
$f : \subseteq X \rightrightarrows Y$ is realized by $F : \mathbb{N}^{\mathbb{N}} \to
\mathbb{N}^{\mathbb{N}}$ when every $\rho$-name $u$ of $x \in \mathrm{dom}(f)$ is mapped to a
$\tau$-name $F(u)$ of some $y \in f(x)$, and continuously realized when $F$ is continuous on the
realizer domain $\mathrm{rdom}_{\rho}(f)$. Specializing to $\mathrm{id}_X$ induces the continuous
translation preorder (`Weihrauch.Representation.Translates`) and continuous equivalence
(`Weihrauch.Representation.Equiv`) on representations, under which Weihrauch jumps satisfy
$\delta \le \delta'$ and commute with countable sequence representations via transposition. We then
develop admissible representations (`Weihrauch.Representation.IsAdmissibleFor` and
`Weihrauch.Representation.IsAdmissibleRep`), prove admissibility of the standard representations on
$\mathbb{N}^{\mathbb{N}}$, $\mathbb{N}$, and $\mathrm{Bool}$, and establish the
Kreitz--Weihrauch--Schr\"oder equivalence between topological continuity of single-valued maps and
continuous realizability.

## Main declarations

- `Weihrauch.Multifunction.realizerDom`, `Weihrauch.Multifunction.IsRealizer`,
  `Weihrauch.Multifunction.choiceRealizer`, `Weihrauch.Multifunction.IsContinuousRealizer`,
  `Weihrauch.Multifunction.IsContinuouslyRealizable`,
  `Weihrauch.Multifunction.exists_not_isRealizer_nat`: realizer domains, classical and continuous
  realizers, continuous realizability, and closure under `id`, `comp`, `prod`, and `Solves`.
- `Weihrauch.Representation.Translates`, `Weihrauch.Representation.Equiv`,
  `Weihrauch.Representation.equivSetoid`,
  `Weihrauch.Representation.Equiv.isContinuouslyRealizable_iff`:
  continuous translation preorder, continuous equivalence `Setoid`, and invariance of continuous
  realizability.
- `Weihrauch.Representation.translates_jump`,
  `Weihrauch.Representation.not_jump_natRep_translates_natRep`,
  `Weihrauch.Representation.equiv_jump_seqRep`: jump translation $\delta \le \delta'$, failure of
  $\delta_{\mathbb{N}}' \le \delta_{\mathbb{N}}$, and jump-sequence commutation
  $(\rho^{\mathbb{N}})' \equiv (\rho')^{\mathbb{N}}$.
- `Weihrauch.Representation.IsAdmissibleFor`, `Weihrauch.Representation.IsAdmissibleRep`,
  `Weihrauch.Representation.IsAdmissibleFor.equiv`,
  `Weihrauch.Representation.isAdmissibleFor_idBaire`,
  `Weihrauch.Representation.isAdmissibleFor_natRep`,
  `Weihrauch.Representation.isAdmissibleFor_boolRep`,
  `Weihrauch.Representation.not_isAdmissibleFor_jump_natRep`,
  `Weihrauch.Representation.not_isAdmissibleRep_jump_natRep`: admissible representations,
  standard instances on Baire space, `ℕ`, and `Bool`, and jump non-admissibility.
- `Weihrauch.Representation.IsAdmissibleFor.continuous_iff_isContinuouslyRealizable`,
  `Weihrauch.Representation.IsAdmissibleRep.continuous_iff_isContinuouslyRealizable`,
  `Weihrauch.Representation.not_isContinuouslyRealizable_lpoFun`: Kreitz--Weihrauch--Schr\"oder
  equivalence and non-realizability of `Weihrauch.lpoFun`.
-/

@[expose] public section

namespace Weihrauch

namespace Multifunction

section Realizers

variable {X Y : Type*}

/-- The realizer domain $\mathrm{rdom}_{\rho}(f) = \{u \in \mathrm{dom}(\rho) \mid
\rho(u) \in \mathrm{dom}(f)\}$ of a partial multi-function $f$ under $\rho$. -/
def realizerDom (f : Multifunction X Y) (ρ : Representation X) : Set (ℕ → ℕ) :=
  {u : ℕ → ℕ | ∃ x, ρ.IsName u x ∧ x ∈ f.dom}

/-- Definitional unfolding of `f.realizerDom ρ`. -/
lemma realizerDom_def (f : Multifunction X Y) (ρ : Representation X) :
    f.realizerDom ρ = {u : ℕ → ℕ | ∃ x, ρ.IsName u x ∧ x ∈ f.dom} :=
  rfl

/-- Membership characterization for the realizer domain `f.realizerDom ρ`. -/
@[simp, grind =]
theorem mem_realizerDom_iff (f : Multifunction X Y) (ρ : Representation X) {u : ℕ → ℕ} :
    u ∈ f.realizerDom ρ ↔ ∃ x, ρ.IsName u x ∧ x ∈ f.dom :=
  Iff.rfl

/-- The realizer domain of a total function `ofFun g` under `ρ` is `ρ.dom`. -/
@[simp]
theorem realizerDom_ofFun (g : X → Y) (ρ : Representation X) :
    (ofFun g).realizerDom ρ = ρ.dom := by
  ext u
  simp

/-- The realizer domain of `Multifunction.id X` under `ρ` is `ρ.dom`. -/
@[simp]
theorem realizerDom_id (ρ : Representation X) :
    (Multifunction.id X).realizerDom ρ = ρ.dom := by
  ext u
  simp

/-- Predicate stating that `F : (ℕ → ℕ) → (ℕ → ℕ)` is a `(ρ, τ)`-realizer of `f`, sending every
`ρ`-name of `x ∈ f.dom` to a `τ`-name of some `y ∈ f x`. -/
def IsRealizer (f : Multifunction X Y) (ρ : Representation X) (τ : Representation Y)
    (F : (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  ∀ u x, ρ.IsName u x → x ∈ f.dom → ∃ y ∈ f x, τ.IsName (F u) y

/-- Definitional unfolding of `f.IsRealizer ρ τ F`. -/
lemma isRealizer_def (f : Multifunction X Y) (ρ : Representation X) (τ : Representation Y)
    (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    f.IsRealizer ρ τ F = (∀ u x, ρ.IsName u x → x ∈ f.dom → ∃ y ∈ f x, τ.IsName (F u) y) :=
  rfl

/-- Pointwise characterization of `(ρ, τ)`-realizers `f.IsRealizer ρ τ F`. -/
@[grind =]
theorem isRealizer_iff (f : Multifunction X Y) (ρ : Representation X) (τ : Representation Y)
    (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    f.IsRealizer ρ τ F ↔ ∀ u x, ρ.IsName u x → x ∈ f.dom → ∃ y ∈ f x, τ.IsName (F u) y :=
  Iff.rfl

/-- A map `F` is a `(ρ, τ)`-realizer of `ofFun g` iff `F u` is a `τ`-name of `g x` whenever `u` is
a `ρ`-name of `x`. -/
@[grind =]
theorem isRealizer_ofFun_iff (g : X → Y) (ρ : Representation X) (τ : Representation Y)
    (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    (ofFun g).IsRealizer ρ τ F ↔ ∀ u x, ρ.IsName u x → τ.IsName (F u) (g x) := by
  simp only [isRealizer_iff, ofFun_dom, Set.mem_univ, ofFun_apply, Set.mem_singleton_iff,
    exists_eq_left, forall_true_left]

/-- Classical `(ρ, τ)`-realizer of `f` choosing a `τ`-name of an acceptable output on
`f.realizerDom ρ` and returning the zero sequence outside `f.realizerDom ρ`. -/
noncomputable def choiceRealizer (f : Multifunction X Y) (ρ : Representation X)
    (τ : Representation Y) (u : ℕ → ℕ) : ℕ → ℕ := by
  classical
  exact if h : u ∈ f.realizerDom ρ then
    τ.someName ((f.mem_dom_iff).mp h.choose_spec.2).choose
  else fun _ ↦ 0

/-- Every partial multi-function `f` admits `f.choiceRealizer ρ τ` as a classical
`(ρ, τ)`-realizer. -/
theorem isRealizer_choiceRealizer (f : Multifunction X Y) (ρ : Representation X)
    (τ : Representation Y) : f.IsRealizer ρ τ (f.choiceRealizer ρ τ) := fun u x hu hx ↦ by
  have hdom : u ∈ f.realizerDom ρ := (f.mem_realizerDom_iff ρ).mpr ⟨x, hu, hx⟩
  have h_eq : hdom.choose = x := hdom.choose_spec.1.unique hu
  let hy := ((f.mem_dom_iff).mp hdom.choose_spec.2).choose_spec
  refine ⟨((f.mem_dom_iff).mp hdom.choose_spec.2).choose, h_eq ▸ hy, ?_⟩
  simp [choiceRealizer, hdom]

/-- Predicate stating that `F` is a continuous `(ρ, τ)`-realizer of `f`, i.e., `F` is continuous
on `f.realizerDom ρ` and is a `(ρ, τ)`-realizer of `f`. -/
def IsContinuousRealizer (f : Multifunction X Y) (ρ : Representation X) (τ : Representation Y)
    (F : (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  ContinuousOn F (f.realizerDom ρ) ∧ f.IsRealizer ρ τ F

/-- Definitional unfolding of `f.IsContinuousRealizer ρ τ F`. -/
lemma isContinuousRealizer_def (f : Multifunction X Y) (ρ : Representation X)
    (τ : Representation Y) (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    f.IsContinuousRealizer ρ τ F = (ContinuousOn F (f.realizerDom ρ) ∧ f.IsRealizer ρ τ F) :=
  rfl

/-- Characterization of continuous `(ρ, τ)`-realizers `f.IsContinuousRealizer ρ τ F`. -/
@[grind =]
theorem isContinuousRealizer_iff (f : Multifunction X Y) (ρ : Representation X)
    (τ : Representation Y) (F : (ℕ → ℕ) → (ℕ → ℕ)) :
    f.IsContinuousRealizer ρ τ F ↔ ContinuousOn F (f.realizerDom ρ) ∧ f.IsRealizer ρ τ F :=
  Iff.rfl

/-- Predicate stating that `f` admits at least one continuous `(ρ, τ)`-realizer. -/
def IsContinuouslyRealizable (f : Multifunction X Y) (ρ : Representation X)
    (τ : Representation Y) : Prop :=
  ∃ F, f.IsContinuousRealizer ρ τ F

/-- Definitional unfolding of `f.IsContinuouslyRealizable ρ τ`. -/
lemma isContinuouslyRealizable_def (f : Multifunction X Y) (ρ : Representation X)
    (τ : Representation Y) :
    f.IsContinuouslyRealizable ρ τ = ∃ F, f.IsContinuousRealizer ρ τ F :=
  rfl

/-- Characterization of continuous realizability `f.IsContinuouslyRealizable ρ τ`. -/
@[simp, grind =]
theorem isContinuouslyRealizable_iff (f : Multifunction X Y) (ρ : Representation X)
    (τ : Representation Y) :
    f.IsContinuouslyRealizable ρ τ ↔ ∃ F, f.IsContinuousRealizer ρ τ F :=
  Iff.rfl

/-- The identity map on Baire space realizes `Multifunction.id X` with respect to `(ρ, ρ)`. -/
theorem isRealizer_id (ρ : Representation X) :
    (Multifunction.id X).IsRealizer ρ ρ _root_.id :=
  fun _ x hu _ ↦ ⟨x, by simp, hu⟩

/-- The identity map on Baire space is a continuous `(ρ, ρ)`-realizer of `Multifunction.id X`. -/
theorem isContinuousRealizer_id (ρ : Representation X) :
    (Multifunction.id X).IsContinuousRealizer ρ ρ _root_.id :=
  ⟨continuousOn_id, isRealizer_id ρ⟩

/-- For every representation `ρ`, `Multifunction.id X` is continuously `(ρ, ρ)`-realizable. -/
theorem isContinuouslyRealizable_id (ρ : Representation X) :
    (Multifunction.id X).IsContinuouslyRealizable ρ ρ :=
  ⟨_root_.id, isContinuousRealizer_id ρ⟩

/-- If `P₁` solves `P₂`, any `(ρ, τ)`-realizer of `P₁` is also a `(ρ, τ)`-realizer of `P₂`. -/
theorem Solves.isRealizer {P₁ P₂ : Multifunction X Y} {ρ : Representation X}
    {τ : Representation Y} {F : (ℕ → ℕ) → (ℕ → ℕ)}
    (h : P₁.Solves P₂) (hF : P₁.IsRealizer ρ τ F) : P₂.IsRealizer ρ τ F := by
  rcases (solves_iff P₁ P₂).mp h with ⟨hdom, hsub⟩
  intro u x hu hx
  rcases hF u x hu (hdom hx) with ⟨y, hy, hname⟩
  exact ⟨y, hsub x hx hy, hname⟩

/-- If `P₁` solves `P₂`, any continuous `(ρ, τ)`-realizer of `P₁` is also a continuous
`(ρ, τ)`-realizer of `P₂`. -/
theorem Solves.isContinuousRealizer {P₁ P₂ : Multifunction X Y} {ρ : Representation X}
    {τ : Representation Y} {F : (ℕ → ℕ) → (ℕ → ℕ)}
    (h : P₁.Solves P₂) (hF : P₁.IsContinuousRealizer ρ τ F) :
    P₂.IsContinuousRealizer ρ τ F := by
  rcases (solves_iff P₁ P₂).mp h with ⟨hdom, -⟩
  refine ⟨hF.1.mono fun u hu ↦ ?_, h.isRealizer hF.2⟩
  rcases (P₂.mem_realizerDom_iff ρ).mp hu with ⟨x, hu_x, hx⟩
  exact (P₁.mem_realizerDom_iff ρ).mpr ⟨x, hu_x, hdom hx⟩

/-- If `P₁` solves `P₂` and `P₁` is continuously `(ρ, τ)`-realizable, then `P₂` is continuously
`(ρ, τ)`-realizable. -/
theorem Solves.isContinuouslyRealizable {P₁ P₂ : Multifunction X Y} {ρ : Representation X}
    {τ : Representation Y} (h : P₁.Solves P₂) (hP₁ : P₁.IsContinuouslyRealizable ρ τ) :
    P₂.IsContinuouslyRealizable ρ τ := by
  rcases hP₁ with ⟨F, hF⟩
  exact ⟨F, h.isContinuousRealizer hF⟩

/-- Negative witness on `ℕ`: the constant-zero sequence map is not a `(natRep, natRep)`-realizer
of `ofFun (· + 1)`. -/
theorem exists_not_isRealizer_nat :
    ∃ F : (ℕ → ℕ) → (ℕ → ℕ),
      ¬ (ofFun (· + 1)).IsRealizer Representation.natRep Representation.natRep F := by
  refine ⟨fun _ _ ↦ 0, fun h ↦ ?_⟩
  have hname := (isRealizer_ofFun_iff (· + 1) Representation.natRep Representation.natRep _).mp h
    (fun _ ↦ 0) 0 (by simp)
  simp at hname

end Realizers

section Closure

variable {X Y Z W : Type*}

/-- Composition of a `(ρ, τ)`-realizer `F` of `f` with a `(τ, σ)`-realizer `G` of `g` yields a
`(ρ, σ)`-realizer `G ∘ F` of `g.comp f`. -/
theorem IsRealizer.comp {g : Multifunction Y Z} {f : Multifunction X Y}
    {ρ : Representation X} {τ : Representation Y} {σ : Representation Z}
    {G F : (ℕ → ℕ) → (ℕ → ℕ)}
    (hg : g.IsRealizer τ σ G) (hf : f.IsRealizer ρ τ F) :
    (g.comp f).IsRealizer ρ σ (G ∘ F) := fun u x hu hx ↦ by
  rcases (mem_comp_dom_iff g f).mp hx with ⟨hx_f, hsub⟩
  rcases hf u x hu hx_f with ⟨y, hy_f, hy_name⟩
  rcases hg (F u) y hy_name (hsub hy_f) with ⟨z, hz_g, hz_name⟩
  exact ⟨z, (mem_comp_iff g f).mpr ⟨hsub, y, hy_f, hz_g⟩, hz_name⟩

/-- Composition of continuous realizers `F` of `f` and `G` of `g` yields a continuous
`(ρ, σ)`-realizer `G ∘ F` of `g.comp f`. -/
theorem IsContinuousRealizer.comp {g : Multifunction Y Z} {f : Multifunction X Y}
    {ρ : Representation X} {τ : Representation Y} {σ : Representation Z}
    {G F : (ℕ → ℕ) → (ℕ → ℕ)}
    (hg : g.IsContinuousRealizer τ σ G) (hf : f.IsContinuousRealizer ρ τ F) :
    (g.comp f).IsContinuousRealizer ρ σ (G ∘ F) := by
  refine ⟨hg.1.comp (hf.1.mono fun u hu ↦ ?_) fun u hu ↦ ?_, hg.2.comp hf.2⟩
  · rcases ((g.comp f).mem_realizerDom_iff ρ).mp hu with ⟨x, hu_x, hx⟩
    exact (f.mem_realizerDom_iff ρ).mpr ⟨x, hu_x, ((mem_comp_dom_iff g f).mp hx).1⟩
  · rcases ((g.comp f).mem_realizerDom_iff ρ).mp hu with ⟨x, hu_x, hx⟩
    rcases (mem_comp_dom_iff g f).mp hx with ⟨hx_f, hsub⟩
    rcases hf.2 u x hu_x hx_f with ⟨y, hy_f, hy_name⟩
    exact (g.mem_realizerDom_iff τ).mpr ⟨y, hy_name, hsub hy_f⟩

/-- Relational composition of continuously realizable multi-functions is continuously realizable. -/
theorem IsContinuouslyRealizable.comp {g : Multifunction Y Z} {f : Multifunction X Y}
    {ρ : Representation X} {τ : Representation Y} {σ : Representation Z}
    (hg : g.IsContinuouslyRealizable τ σ) (hf : f.IsContinuouslyRealizable ρ τ) :
    (g.comp f).IsContinuouslyRealizable ρ σ := by
  rcases hg with ⟨G, hG⟩
  rcases hf with ⟨F, hF⟩
  exact ⟨G ∘ F, hG.comp hF⟩

/-- Interleaving `F` on `evenSubseq` and `G` on `oddSubseq` realizes the product `f.prod g` with
respect to `(ρ.prod σ, τ.prod ω)`. -/
theorem IsRealizer.prod {f : Multifunction X Y} {g : Multifunction Z W}
    {ρ : Representation X} {τ : Representation Y}
    {σ : Representation Z} {ω : Representation W}
    {F G : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : f.IsRealizer ρ τ F) (hg : g.IsRealizer σ ω G) :
    (f.prod g).IsRealizer (ρ.prod σ) (τ.prod ω)
      (fun w ↦ interleaveSeq (F (evenSubseq w)) (G (oddSubseq w))) := fun w p hw hp ↦ by
  rcases (ρ.isName_prod_iff σ).mp hw with ⟨hw₁, hw₂⟩
  simp only [prod_dom, Set.mem_prod] at hp
  rcases hf (evenSubseq w) p.1 hw₁ hp.1 with ⟨y, hy, hy_name⟩
  rcases hg (oddSubseq w) p.2 hw₂ hp.2 with ⟨z, hz, hz_name⟩
  refine ⟨(y, z), (mem_prod_iff f g).mpr ⟨hy, hz⟩, ?_⟩
  rw [τ.isName_prod_iff ω, evenSubseq_interleaveSeq, oddSubseq_interleaveSeq]
  exact ⟨hy_name, hz_name⟩

/-- Interleaving continuous realizers `F` of `f` and `G` of `g` yields a continuous realizer of
`f.prod g` with respect to `(ρ.prod σ, τ.prod ω)`. -/
theorem IsContinuousRealizer.prod {f : Multifunction X Y} {g : Multifunction Z W}
    {ρ : Representation X} {τ : Representation Y}
    {σ : Representation Z} {ω : Representation W}
    {F G : (ℕ → ℕ) → (ℕ → ℕ)}
    (hf : f.IsContinuousRealizer ρ τ F) (hg : g.IsContinuousRealizer σ ω G) :
    (f.prod g).IsContinuousRealizer (ρ.prod σ) (τ.prod ω)
      (fun w ↦ interleaveSeq (F (evenSubseq w)) (G (oddSubseq w))) := by
  have hF : ContinuousOn (fun w ↦ F (evenSubseq w)) ((f.prod g).realizerDom (ρ.prod σ)) := by
    refine hf.1.comp continuous_evenSubseq.continuousOn fun w hw ↦ ?_
    rcases ((f.prod g).mem_realizerDom_iff (ρ.prod σ)).mp hw with ⟨p, hw_p, hp⟩
    simp only [prod_dom, Set.mem_prod] at hp
    exact (f.mem_realizerDom_iff ρ).mpr ⟨p.1, ((ρ.isName_prod_iff σ).mp hw_p).1, hp.1⟩
  have hG : ContinuousOn (fun w ↦ G (oddSubseq w)) ((f.prod g).realizerDom (ρ.prod σ)) := by
    refine hg.1.comp continuous_oddSubseq.continuousOn fun w hw ↦ ?_
    rcases ((f.prod g).mem_realizerDom_iff (ρ.prod σ)).mp hw with ⟨p, hw_p, hp⟩
    simp only [prod_dom, Set.mem_prod] at hp
    exact (g.mem_realizerDom_iff σ).mpr ⟨p.2, ((ρ.isName_prod_iff σ).mp hw_p).2, hp.2⟩
  exact ⟨continuous_interleaveSeq.comp_continuousOn (hF.prodMk hG), hf.2.prod hg.2⟩

/-- Cartesian product of continuously realizable multi-functions is continuously realizable. -/
theorem IsContinuouslyRealizable.prod {f : Multifunction X Y} {g : Multifunction Z W}
    {ρ : Representation X} {τ : Representation Y}
    {σ : Representation Z} {ω : Representation W}
    (hf : f.IsContinuouslyRealizable ρ τ) (hg : g.IsContinuouslyRealizable σ ω) :
    (f.prod g).IsContinuouslyRealizable (ρ.prod σ) (τ.prod ω) := by
  rcases hf with ⟨F, hF⟩
  rcases hg with ⟨G, hG⟩
  exact ⟨fun w ↦ interleaveSeq (F (evenSubseq w)) (G (oddSubseq w)), hF.prod hG⟩

end Closure

end Multifunction

namespace Representation

section Translations

variable {X Y : Type*}

/-- Continuous translation preorder `ρ.Translates τ` (`ρ ≤ τ`), stating that `Multifunction.id X`
is continuously `(ρ, τ)`-realizable. -/
def Translates (ρ τ : Representation X) : Prop :=
  (Multifunction.id X).IsContinuouslyRealizable ρ τ

/-- Definitional unfolding of `ρ.Translates τ`. -/
lemma translates_def (ρ τ : Representation X) :
    ρ.Translates τ = (Multifunction.id X).IsContinuouslyRealizable ρ τ :=
  rfl

/-- Characterization of `ρ.Translates τ` via a map `F` continuous on `ρ.dom` sending every `ρ`-name
of `x` to a `τ`-name of `x`. -/
theorem translates_iff_exists (ρ τ : Representation X) :
    ρ.Translates τ ↔
      ∃ F : (ℕ → ℕ) → (ℕ → ℕ), ContinuousOn F ρ.dom ∧ ∀ u x, ρ.IsName u x → τ.IsName (F u) x := by
  simp only [translates_def, Multifunction.isContinuouslyRealizable_iff,
    Multifunction.isContinuousRealizer_iff, Multifunction.realizerDom_id,
    Multifunction.isRealizer_iff, Multifunction.id_dom, Set.mem_univ, Multifunction.id_apply,
    Set.mem_singleton_iff, exists_eq_left, forall_true_left]

/-- Every representation continuously translates to itself. -/
@[refl]
theorem Translates.refl (ρ : Representation X) : ρ.Translates ρ :=
  Multifunction.isContinuouslyRealizable_id ρ

/-- Transitivity of continuous translation between representations. -/
theorem Translates.trans {ρ τ σ : Representation X}
    (h₁ : ρ.Translates τ) (h₂ : τ.Translates σ) : ρ.Translates σ := by
  have h := h₂.comp h₁
  rwa [Multifunction.id_comp] at h

/-- Continuous equivalence `ρ.Equiv τ` (`ρ ≡ τ`) of two representations of `X`, holding when each
continuously translates to the other. -/
def Equiv (ρ τ : Representation X) : Prop :=
  ρ.Translates τ ∧ τ.Translates ρ

/-- Definitional unfolding of `ρ.Equiv τ`. -/
lemma equiv_def (ρ τ : Representation X) :
    ρ.Equiv τ = (ρ.Translates τ ∧ τ.Translates ρ) :=
  rfl

/-- Characterization of continuous equivalence `ρ.Equiv τ` as mutual continuous translation. -/
@[grind =]
theorem equiv_iff (ρ τ : Representation X) :
    ρ.Equiv τ ↔ ρ.Translates τ ∧ τ.Translates ρ :=
  Iff.rfl

/-- Reflexivity of continuous equivalence of representations. -/
@[refl]
theorem Equiv.refl (ρ : Representation X) : ρ.Equiv ρ :=
  ⟨Translates.refl ρ, Translates.refl ρ⟩

/-- Symmetry of continuous equivalence of representations. -/
@[symm]
theorem Equiv.symm {ρ τ : Representation X} (h : ρ.Equiv τ) : τ.Equiv ρ :=
  ⟨h.2, h.1⟩

/-- Transitivity of continuous equivalence of representations. -/
theorem Equiv.trans {ρ τ σ : Representation X} (h₁ : ρ.Equiv τ) (h₂ : τ.Equiv σ) :
    ρ.Equiv σ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- `Setoid` on `Representation X` induced by continuous equivalence `Equiv`. -/
@[instance_reducible]
def equivSetoid (X : Type*) : Setoid (Representation X) where
  r := Equiv
  iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Pre-composing with a continuous domain translation `ρ₁.Translates ρ₂` pulls back continuous
`(ρ₂, τ)`-realizability to `(ρ₁, τ)`-realizability. -/
theorem Translates.realizable_of_dom {f : Multifunction X Y} {ρ₁ ρ₂ : Representation X}
    {τ : Representation Y} (hρ : ρ₁.Translates ρ₂) (hf : f.IsContinuouslyRealizable ρ₂ τ) :
    f.IsContinuouslyRealizable ρ₁ τ := by
  have h := hf.comp hρ
  rwa [Multifunction.comp_id] at h

/-- Post-composing with a continuous codomain translation `τ₁.Translates τ₂` pushes forward
continuous `(ρ, τ₁)`-realizability to `(ρ, τ₂)`-realizability. -/
theorem Translates.realizable_of_cod {f : Multifunction X Y} {ρ : Representation X}
    {τ₁ τ₂ : Representation Y} (hτ : τ₁.Translates τ₂) (hf : f.IsContinuouslyRealizable ρ τ₁) :
    f.IsContinuouslyRealizable ρ τ₂ := by
  have h := hτ.comp hf
  rwa [Multifunction.id_comp] at h

/-- Continuous realizability of a partial multi-function `f` is invariant under replacing domain
and codomain representations by continuously equivalent ones. -/
theorem Equiv.isContinuouslyRealizable_iff {f : Multifunction X Y}
    {ρ₁ ρ₂ : Representation X} {τ₁ τ₂ : Representation Y}
    (hρ : ρ₁.Equiv ρ₂) (hτ : τ₁.Equiv τ₂) :
    f.IsContinuouslyRealizable ρ₁ τ₁ ↔ f.IsContinuouslyRealizable ρ₂ τ₂ :=
  ⟨fun hf ↦ hτ.1.realizable_of_cod (hρ.2.realizable_of_dom hf),
   fun hf ↦ hτ.2.realizable_of_cod (hρ.1.realizable_of_dom hf)⟩

/-- Every representation `δ` continuously translates to its Weihrauch jump `δ.jump` via constant
sequence pairing `q ↦ pairSeq (fun _ ↦ q)`. -/
theorem translates_jump (δ : Representation X) : δ.Translates δ.jump := by
  refine (translates_iff_exists δ δ.jump).mpr ⟨fun q ↦ pairSeq (fun _ ↦ q), ?_, fun q x hq ↦ ?_⟩
  · exact (continuous_pairSeq.comp (continuous_pi fun _ ↦ continuous_id)).continuousOn
  · exact (δ.isName_jump_iff).mpr ⟨q, by simp, hq⟩

/-- The jump `natRep.jump` does not continuously translate back to `natRep`. -/
theorem not_jump_natRep_translates_natRep : ¬ natRep.jump.Translates natRep := fun h ↦ by
  rcases (translates_iff_exists natRep.jump natRep).mp h with ⟨F, hF_cont, hF_name⟩
  apply not_isContinuous_jump_natRep
  rw [isContinuous_iff]
  have h_eq : natRep.jump.restrictDom = fun u : natRep.jump.dom ↦ F u.val 0 :=
    funext fun u ↦ (isName_natRep_iff.mp (hF_name u.val _ (natRep.jump.isName_restrictDom u))).symm
  rw [h_eq]
  exact (continuous_apply 0).comp (continuousOn_iff_continuous_domRestrict.mp hF_cont)

/-- The jump of a sequence representation `ρ.seqRep.jump` is continuously equivalent to the
sequence representation of the jump `ρ.jump.seqRep`, witnessed in both directions by
`transposeSeq`. -/
theorem equiv_jump_seqRep (ρ : Representation X) : ρ.seqRep.jump.Equiv ρ.jump.seqRep := by
  refine ⟨(translates_iff_exists _ _).mpr ⟨transposeSeq, continuous_transposeSeq.continuousOn,
      fun w x hw ↦ ?_⟩,
    (translates_iff_exists _ _).mpr ⟨transposeSeq, continuous_transposeSeq.continuousOn,
      fun w x hw ↦ ?_⟩⟩
  · rcases (ρ.seqRep.isName_jump_iff).mp hw with ⟨q, ht, hq⟩
    refine (ρ.jump.isName_seqRep_iff).mpr fun n ↦ (ρ.isName_jump_iff).mpr ⟨unpairSeq q n, ?_, ?_⟩
    · exact tendsto_unpairSeq_transposeSeq_iff.mp ht n
    · exact (ρ.isName_seqRep_iff).mp hq n
  · choose r hr_lim hr_name using fun n ↦
      (ρ.isName_jump_iff).mp ((ρ.jump.isName_seqRep_iff).mp hw n)
    refine (ρ.seqRep.isName_jump_iff).mpr ⟨pairSeq r, ?_, ?_⟩
    · exact tendsto_unpairSeq_transposeSeq_iff.mpr fun n ↦ by simpa using hr_lim n
    · exact (ρ.isName_seqRep_iff).mpr fun n ↦ by simpa using hr_name n

end Translations

section Admissibility

variable {X Y : Type*}

/-- A representation `ρ` of a topological space `X` is admissible for `X` when `ρ` is continuous
and every continuous representation `σ` of `X` continuously translates to `ρ`. -/
def IsAdmissibleFor [TopologicalSpace X] (ρ : Representation X) : Prop :=
  ρ.IsContinuous ∧ ∀ σ : Representation X, σ.IsContinuous → σ.Translates ρ

/-- Definitional unfolding of `ρ.IsAdmissibleFor`. -/
lemma isAdmissibleFor_def [TopologicalSpace X] (ρ : Representation X) :
    ρ.IsAdmissibleFor =
      (ρ.IsContinuous ∧ ∀ σ : Representation X, σ.IsContinuous → σ.Translates ρ) :=
  rfl

/-- Characterization of admissibility `ρ.IsAdmissibleFor` for a topological space `X`. -/
@[grind =]
theorem isAdmissibleFor_iff [TopologicalSpace X] (ρ : Representation X) :
    ρ.IsAdmissibleFor ↔
      ρ.IsContinuous ∧ ∀ σ : Representation X, σ.IsContinuous → σ.Translates ρ :=
  Iff.rfl

/-- A representation `ρ` of a type `X` is an admissible representation when it is admissible with
respect to its own coinduced final topology `ρ.finalTopology`. -/
def IsAdmissibleRep (ρ : Representation X) : Prop :=
  @IsAdmissibleFor X ρ.finalTopology ρ

/-- Definitional unfolding of `ρ.IsAdmissibleRep`. -/
lemma isAdmissibleRep_def (ρ : Representation X) :
    ρ.IsAdmissibleRep = @IsAdmissibleFor X ρ.finalTopology ρ :=
  rfl

/-- Characterization of `ρ.IsAdmissibleRep` via admissibility for `ρ.finalTopology`. -/
@[grind =]
theorem isAdmissibleRep_iff (ρ : Representation X) :
    ρ.IsAdmissibleRep ↔ @IsAdmissibleFor X ρ.finalTopology ρ :=
  Iff.rfl

/-- Any two representations admissible for the same topological space are continuously
equivalent. -/
theorem IsAdmissibleFor.equiv [TopologicalSpace X] {ρ τ : Representation X}
    (hρ : ρ.IsAdmissibleFor) (hτ : τ.IsAdmissibleFor) : ρ.Equiv τ :=
  ⟨hτ.2 ρ hρ.1, hρ.2 τ hτ.1⟩

/-- The identity representation `idBaire` is admissible for Baire space `ℕ → ℕ`. -/
theorem isAdmissibleFor_idBaire : idBaire.IsAdmissibleFor := by
  refine ⟨isContinuous_idBaire, fun σ hσ ↦ (translates_iff_exists σ idBaire).mpr ?_⟩
  classical
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦ if hu : u ∈ σ.dom then σ.restrictDom ⟨u, hu⟩ else fun _ ↦ 0
  have h_eq : σ.dom.domRestrict F = σ.restrictDom :=
    funext fun ⟨u, hu⟩ ↦ dite_eq_left_of_eq_true (eq_true hu)
  refine ⟨F, continuousOn_iff_continuous_domRestrict.mpr (h_eq ▸ (σ.isContinuous_iff).mp hσ),
    fun u x hu ↦ ?_⟩
  have hu_dom : u ∈ σ.dom := hu.mem_dom
  have hFu : F u = σ.restrictDom ⟨u, hu_dom⟩ := dite_eq_left_of_eq_true (eq_true hu_dom)
  rw [isName_idBaire_iff, hFu, restrictDom_apply, hu.eval_eq hu_dom]

/-- The identity representation `idBaire` is an admissible representation. -/
theorem isAdmissibleRep_idBaire : idBaire.IsAdmissibleRep := by
  rw [isAdmissibleRep_iff, finalTopology_idBaire]
  exact isAdmissibleFor_idBaire

/-- The standard discrete representation `natRep` is admissible for `ℕ`. -/
theorem isAdmissibleFor_natRep : natRep.IsAdmissibleFor := by
  refine ⟨isContinuous_natRep, fun σ hσ ↦ (translates_iff_exists σ natRep).mpr ?_⟩
  classical
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦
    if hu : u ∈ σ.dom then fun _ ↦ σ.restrictDom ⟨u, hu⟩ else fun _ ↦ 0
  have h_eq : σ.dom.domRestrict F = (fun (n : ℕ) (_ : ℕ) ↦ n) ∘ σ.restrictDom :=
    funext fun ⟨u, hu⟩ ↦ dite_eq_left_of_eq_true (eq_true hu)
  have h_cont : Continuous (σ.dom.domRestrict F) :=
    h_eq ▸ (continuous_pi fun _ ↦ continuous_id).comp ((σ.isContinuous_iff).mp hσ)
  refine ⟨F, continuousOn_iff_continuous_domRestrict.mpr h_cont, fun u n hu ↦ ?_⟩
  have hu_dom : u ∈ σ.dom := hu.mem_dom
  have hFu : F u = fun _ ↦ σ.restrictDom ⟨u, hu_dom⟩ := dite_eq_left_of_eq_true (eq_true hu_dom)
  rw [isName_natRep_iff, hFu, restrictDom_apply, hu.eval_eq hu_dom]

/-- The standard discrete representation `natRep` is an admissible representation. -/
theorem isAdmissibleRep_natRep : natRep.IsAdmissibleRep := by
  rw [isAdmissibleRep_iff, finalTopology_natRep]
  exact isAdmissibleFor_natRep

/-- The standard discrete representation `boolRep` is admissible for `Bool`. -/
theorem isAdmissibleFor_boolRep : boolRep.IsAdmissibleFor := by
  refine ⟨isContinuous_boolRep, fun σ hσ ↦ (translates_iff_exists σ boolRep).mpr ?_⟩
  classical
  let F : (ℕ → ℕ) → (ℕ → ℕ) := fun u ↦
    if hu : u ∈ σ.dom then fun _ ↦ if σ.restrictDom ⟨u, hu⟩ then 0 else 1 else fun _ ↦ 0
  have h_eq : σ.dom.domRestrict F =
      (fun (b : Bool) (_ : ℕ) ↦ if b then (0 : ℕ) else 1) ∘ σ.restrictDom :=
    funext fun ⟨u, hu⟩ ↦ dite_eq_left_of_eq_true (eq_true hu)
  have h_cont : Continuous (σ.dom.domRestrict F) :=
    h_eq ▸ continuous_of_discreteTopology.comp ((σ.isContinuous_iff).mp hσ)
  refine ⟨F, continuousOn_iff_continuous_domRestrict.mpr h_cont, fun u b hu ↦ ?_⟩
  have hu_dom : u ∈ σ.dom := hu.mem_dom
  have hFu : F u = fun _ ↦ if σ.restrictDom ⟨u, hu_dom⟩ then 0 else 1 :=
    dite_eq_left_of_eq_true (eq_true hu_dom)
  rw [isName_boolRep_iff, hFu, restrictDom_apply, hu.eval_eq hu_dom]
  cases b <;> rfl

/-- The standard discrete representation `boolRep` is an admissible representation. -/
theorem isAdmissibleRep_boolRep : boolRep.IsAdmissibleRep := by
  rw [isAdmissibleRep_iff, finalTopology_boolRep]
  exact isAdmissibleFor_boolRep

/-- The jump `natRep.jump` is not admissible for discrete `ℕ`. -/
theorem not_isAdmissibleFor_jump_natRep : ¬ natRep.jump.IsAdmissibleFor :=
  fun h ↦ not_isContinuous_jump_natRep h.1

/-- Kreitz--Weihrauch--Schr\"oder equivalence: when `X` carries `ρ.finalTopology` and `τ` is
admissible for `Y`, a function `f : X → Y` is continuous if and only if `Multifunction.ofFun f` is
continuously `(ρ, τ)`-realizable. -/
theorem IsAdmissibleFor.continuous_iff_isContinuouslyRealizable
    [TopologicalSpace X] [TopologicalSpace Y] {ρ : Representation X} {τ : Representation Y}
    (hX : ‹TopologicalSpace X› = ρ.finalTopology) (hτ : τ.IsAdmissibleFor) (f : X → Y) :
    Continuous f ↔ (Multifunction.ofFun f).IsContinuouslyRealizable ρ τ := by
  rw [hX]
  refine ⟨fun hf ↦ ?_, fun ⟨F, hF_cont, hF_real⟩ ↦ ?_⟩
  · have h_comp : Continuous (f ∘ ρ.restrictDom) := continuous_def.mpr fun U hU ↦
      (ρ.isOpen_finalTopology_iff (f ⁻¹' U)).mp
        ((@continuous_def X Y ρ.finalTopology _ f).mp hf U hU)
    let σ := coprodLeft ρ.dom (f ∘ ρ.restrictDom) τ
    have hσ : σ.IsContinuous := isContinuous_coprodLeft h_comp hτ.1
    rcases (translates_iff_exists σ τ).mp (hτ.2 σ hσ) with ⟨G, hG_cont, hG_name⟩
    refine ⟨fun u ↦ G (prependNat 0 u), ?_,
      (Multifunction.isRealizer_ofFun_iff f ρ τ _).mpr fun u x hu ↦ ?_⟩
    · rw [Multifunction.realizerDom_ofFun]
      exact hG_cont.comp (continuous_prependNat 0).continuousOn fun u hu ↦
        (isName_coprodLeft_prependNat_zero ρ.dom (f ∘ ρ.restrictDom) τ hu).mem_dom
    · have hu_dom : u ∈ ρ.dom := hu.mem_dom
      have h_fx : (f ∘ ρ.restrictDom) ⟨u, hu_dom⟩ = f x := congrArg f (hu.eval_eq hu_dom)
      exact hG_name (prependNat 0 u) (f x)
        (h_fx ▸ isName_coprodLeft_prependNat_zero ρ.dom (f ∘ ρ.restrictDom) τ hu_dom)
  · rw [Multifunction.realizerDom_ofFun] at hF_cont
    have hF_name := (Multifunction.isRealizer_ofFun_iff f ρ τ F).mp hF_real
    have hmem : ∀ u : ρ.dom, F u.val ∈ τ.dom :=
      fun u ↦ (hF_name u.val _ (ρ.isName_restrictDom u)).mem_dom
    let φ : ρ.dom → τ.dom := fun u ↦ ⟨F u.val, hmem u⟩
    have hφ_cont : Continuous φ :=
      (continuousOn_iff_continuous_domRestrict.mp hF_cont).subtype_mk hmem
    have h_eq : f ∘ ρ.restrictDom = τ.restrictDom ∘ φ := funext fun u ↦
      ((hF_name u.val _ (ρ.isName_restrictDom u)).eval_eq (hmem u)).symm
    have h_comp_cont : Continuous (f ∘ ρ.restrictDom) :=
      h_eq ▸ ((τ.isContinuous_iff).mp hτ.1).comp hφ_cont
    exact (@continuous_def X Y ρ.finalTopology _ f).mpr fun U hU ↦
      (ρ.isOpen_finalTopology_iff (f ⁻¹' U)).mpr (hU.preimage h_comp_cont)

/-- Kreitz--Weihrauch--Schr\"oder equivalence for an admissible representation `τ`: a map
`f : X → Y` is continuous from `ρ.finalTopology` to `τ.finalTopology` if and only if
`Multifunction.ofFun f` is continuously `(ρ, τ)`-realizable. -/
theorem IsAdmissibleRep.continuous_iff_isContinuouslyRealizable
    {ρ : Representation X} {τ : Representation Y} (hτ : τ.IsAdmissibleRep) (f : X → Y) :
    @Continuous X Y ρ.finalTopology τ.finalTopology f ↔
      (Multifunction.ofFun f).IsContinuouslyRealizable ρ τ :=
  @IsAdmissibleFor.continuous_iff_isContinuouslyRealizable X Y
    ρ.finalTopology τ.finalTopology ρ τ rfl hτ f

/-- The jump `natRep.jump` is not an admissible representation even for its own final topology. -/
theorem not_isAdmissibleRep_jump_natRep : ¬ natRep.jump.IsAdmissibleRep := fun h ↦ by
  classical
  rcases TopologicalSpace.exists_dense_seq (ℕ → ℕ) with ⟨d, hd⟩
  let ind : Set (ℕ → ℕ) → (ℕ → ℕ) → ℕ := fun S u ↦ if u ∈ S then 1 else 0
  have h_real : ∀ S, (Multifunction.ofFun (ind S)).IsContinuouslyRealizable idBaire natRep.jump :=
    fun S ↦ (h.continuous_iff_isContinuouslyRealizable (ind S)).mp <| by
      rw [finalTopology_idBaire, finalTopology_jump]
      exact continuous_top
  choose F hF using h_real
  have hF_cont : ∀ S, Continuous (F S) := fun S ↦ by
    have hc := (hF S).1
    rw [Multifunction.realizerDom_ofFun, idBaire_dom, continuousOn_univ] at hc
    exact hc
  refine Function.cantor_injective (fun S ↦ pairSeq (F S ∘ d)) fun S₁ S₂ h_eq ↦ ?_
  have hd_eq : F S₁ ∘ d = F S₂ ∘ d := by simpa using congrArg unpairSeq h_eq
  have hF_eq : F S₁ = F S₂ := DenseRange.equalizer hd (hF_cont S₁) (hF_cont S₂) hd_eq
  ext u
  have hn₁ := (Multifunction.isRealizer_ofFun_iff (ind S₁) idBaire natRep.jump (F S₁)).mp (hF S₁).2
    u u (by simp)
  have hn₂ := (Multifunction.isRealizer_ofFun_iff (ind S₂) idBaire natRep.jump (F S₂)).mp (hF S₂).2
    u u (by simp)
  have hind : ind S₁ u = ind S₂ u := hn₁.unique (hF_eq ▸ hn₂)
  constructor <;> intro hu <;> by_contra hnu <;> simp [ind, hu, hnu] at hind

/-- The Limited Principle of Omniscience indicator `lpoFun` is not continuously
`(idBaire, boolRep)`-realizable. -/
theorem not_isContinuouslyRealizable_lpoFun :
    ¬ (Multifunction.ofFun lpoFun).IsContinuouslyRealizable idBaire boolRep :=
  (isAdmissibleFor_boolRep.continuous_iff_isContinuouslyRealizable
    finalTopology_idBaire.symm lpoFun).not.mp not_continuous_lpoFun

end Admissibility

end Representation

end Weihrauch
