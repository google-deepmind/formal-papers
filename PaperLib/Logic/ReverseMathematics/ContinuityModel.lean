module

public import PaperLib.Logic.ReverseMathematics.SimpleTypeModel

/-!
# Sequential Convergence-Space Continuous-Functional Model for Higher-Order Reverse Mathematics

This module constructs Kleene–Kreisel sequential convergence spaces (`SeqConvSpace`) and the
associated continuous-functional finite-type structure `TypeStructure.continuous` over
`SimpleType`, proving under standard Lean axioms that `TypeStructure.continuous` models
$\mathsf{RCA}_0^\omega + (\mathsf{MUC})$ while refuting Kleene's $(\exists^2)$, $(\mu_0)$, $(\mu)$,
and $\mathsf{ACA}_0^\omega$:

- Kuratowski–Urysohn sequential convergence spaces `SeqConvSpace` closed under the discrete ground
  space `natConvSpace` over $\mathbb{N}$ and continuous-convergence function spaces
  `arrowConvSpace A B` (where `lim_urysohn` ensures closure of `arrowConvSpace` under `lim_splice`
  and `lim_interleave`, and `lim_splice` on the domain supports `lim_subseq` on `arrowConvSpace`),
  yielding the finite-type hierarchy `convTypeSpace : SimpleType → SeqConvSpace` and
  `TypeStructure.continuous : TypeStructure`;
- combinatory completeness (`continuous_hasCombinators`), primitive-recursive arithmetic operations
  including type-$0$ recursion (`continuous_hasArithOps`), quantifier-free induction
  (`continuous_modelsQFIA`), quantifier-free choice (`continuous_modelsQFAC10`), full second-order
  $\omega$-model $\mathcal{P}(\mathbb{N})$ (`continuous_omegaModel`), $\mathsf{RCA}_0^\omega$
  (`continuous_isRCA0Omega`), and $\mathsf{RCA}_0$ (`continuous_modelsRCA0`);
- equivalence of `convTypeSpace (.base ⇒ .base)` convergence with pointwise stabilization on
  $\mathbb{N} \to \mathbb{N}$, sequential compactness of $\mathbb{N} \to \mathrm{Fin}\;2$ yielding
  a minimal uniform modulus of continuity `mucFunctional` continuous in the type-$2$ input,
  satisfaction of uniform continuity ($\mathsf{MUC}$) (`continuous_modelsMUC`), and refutation of
  $(\exists^2)$ (`continuous_not_modelsExists2`) and $\mathsf{ACA}_0^\omega$
  (`continuous_not_isACA0Omega`).

## Main declarations

- `SeqConvSpace`, `SeqConvSpace.lim_interleave`, `natConvSpace`, `arrowConvSpace`,
  `natFunToArrow`, `convConst`, `convSubst`, `convTypeSpace`.
- `TypeStructure.continuous`, `TypeStructure.continuous_natCarrier`,
  `TypeStructure.continuous_carrier`, `TypeStructure.continuous_ofNat`,
  `TypeStructure.continuous_toNat`, `TypeStructure.continuous_evalNat`,
  `TypeStructure.continuous_app`, `TypeStructure.continuous_evalNat1`,
  `TypeStructure.continuous_evalApp2`, `TypeStructure.continuous_evalApp2Fun`,
  `TypeStructure.continuous_omegaModel`.
- `TypeStructure.continuous_hasCombinators`, `TypeStructure.continuous_hasArithOps`,
  `TypeStructure.continuous_modelsQFIA`, `TypeStructure.continuous_modelsQFAC10`,
  `TypeStructure.continuous_isRCA0Omega`, `TypeStructure.continuous_modelsRCA0`.
- `TypeStructure.mucFunctional`, `TypeStructure.continuous_mucFunctional`,
  `TypeStructure.continuous_modelsMUC`, `TypeStructure.ModelsMUC.not_modelsExists2`,
  `TypeStructure.ModelsMUC.not_modelsCInj`, `TypeStructure.continuous_not_modelsExists2`,
  `TypeStructure.continuous_not_isACA0Omega`, `TypeStructure.continuous_not_modelsMu0`,
  `TypeStructure.continuous_not_modelsMu`, `TypeStructure.continuous_not_modelsCInj`,
  `TypeStructure.continuous_not_modelsCBij`, `TypeStructure.continuous_not_modelsCEnum`,
  `TypeStructure.continuous_ne_full`, `TypeStructure.continuous_separation`.

## Source correspondence

- Higher-order continuous-functional model infrastructure over `SimpleType` and `TypeStructure`,
  interfacing with `PaperLib.Computability.TypeTheory.SimpleType` and
  `PaperLib.Logic.ReverseMathematics.SimpleTypeModel`.
-/

@[expose] public section

open scoped SimpleType

section SequentialConvergenceSpaces

/-- Sequential convergence space ($L^*$-space) equipped with a unique-limit convergence relation
closed under constants, subsequences, eventual equality, splicing with the limit, and Urysohn's
subsequence-of-subsequence axiom. -/
structure SeqConvSpace : Type 1 where
  /-- Underlying carrier type. -/
  carrier : Type
  /-- Sequential convergence graph `{(u, x) | u_n → x}`. -/
  limSet : Set ((ℕ → carrier) × carrier)
  /-- Constant sequences converge to their constant value. -/
  lim_const : ∀ x, ((fun _ ↦ x), x) ∈ limSet
  /-- Limits of convergent sequences are unique. -/
  lim_unique : ∀ u x y, (u, x) ∈ limSet → (u, y) ∈ limSet → x = y
  /-- Convergence is preserved under passing to strictly monotone subsequences. -/
  lim_subseq : ∀ u x (φ : ℕ → ℕ), StrictMono φ → (u, x) ∈ limSet → (u ∘ φ, x) ∈ limSet
  /-- Convergence is invariant under changing finitely many initial terms. -/
  lim_eventually_eq : ∀ u v x, (∃ N, ∀ n ≥ N, u n = v n) → (u, x) ∈ limSet → (v, x) ∈ limSet
  /-- Splicing a convergent sequence along a strictly monotone index map with the limit yields a
  sequence with the same limit. -/
  lim_splice : ∀ u x (φ : ℕ → ℕ), StrictMono φ → (u, x) ∈ limSet →
    ∀ v, (∀ m, ((∀ k, φ k ≠ m) → v m = x) ∧ ∀ k, v (φ k) = u k) → (v, x) ∈ limSet
  /-- Urysohn axiom: if every subsequence admits a further subsequence converging to $x$, then the
  sequence itself converges to $x$. -/
  lim_urysohn : ∀ u x,
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ (u ∘ φ ∘ ψ, x) ∈ limSet) →
      (u, x) ∈ limSet

namespace SeqConvSpace

/-- Sequential convergence relation `A.lim u x` ($u_n \to x$). -/
abbrev lim (A : SeqConvSpace) (u : ℕ → A.carrier) (x : A.carrier) : Prop :=
  (u, x) ∈ A.limSet

/-- Extensionality for `SeqConvSpace`: two spaces with identical carriers and limits are equal. -/
@[ext]
theorem ext {A B : SeqConvSpace} (hc : A.carrier = B.carrier)
    (hl : HEq A.lim B.lim) : A = B := by
  rcases A with ⟨cA, lA, _, _, _, _, _, _⟩
  rcases B with ⟨cB, lB, _, _, _, _, _, _⟩
  dsimp at hc; subst hc
  have hlim : lA = lB := Set.ext fun ⟨u, x⟩ ↦ iff_of_eq (congrFun (congrFun (eq_of_heq hl) u) x)
  subst hlim; rfl

/-- Interleaving two sequences converging to $x$ along a strictly monotone index map $\varphi$ and
its complement preserves convergence to $x$. -/
theorem lim_interleave (A : SeqConvSpace) {u₁ u₂ : ℕ → A.carrier} {x : A.carrier}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (h₁ : A.lim u₁ x) (h₂ : A.lim u₂ x)
    {v : ℕ → A.carrier} (hv : ∀ m, ((∀ k, φ k ≠ m) → v m = u₂ m) ∧ ∀ k, v (φ k) = u₁ k) :
    A.lim v x := by
  classical
  refine A.lim_urysohn v x fun α hα ↦ ?_
  by_cases hfull : ∃ M : ℕ, ∀ m ≥ M, ∃ k : ℕ, φ k = α m
  · obtain ⟨M, hM⟩ := hfull
    let ψ : ℕ → ℕ := fun m ↦ M + m
    have hψ : StrictMono ψ := fun _ _ h ↦ Nat.add_lt_add_left h M
    let g : ℕ → ℕ := fun m ↦ Classical.choose (hM (M + m) (Nat.le_add_right M m))
    have hg_eq : ∀ m, φ (g m) = α (ψ m) := fun m ↦
      Classical.choose_spec (hM (M + m) (Nat.le_add_right M m))
    have hg : StrictMono g := fun m₁ m₂ hm ↦ by
      refine hφ.lt_iff_lt.mp ?_
      rw [hg_eq m₁, hg_eq m₂]
      exact hα (hψ hm)
    refine ⟨ψ, hψ, ?_⟩
    have hcomp : v ∘ α ∘ ψ = u₁ ∘ g := funext fun m ↦ by
      change v (α (ψ m)) = u₁ (g m)
      rw [← hg_eq m]
      exact (hv (φ (g m))).2 (g m)
    rw [hcomp]
    exact A.lim_subseq u₁ x g hg h₁
  · push Not at hfull
    have hfreq : ∃ᶠ m in Filter.atTop, ∀ k : ℕ, φ k ≠ α m := Filter.frequently_atTop.2 hfull
    obtain ⟨ψ, hψ, hnot⟩ := Filter.extraction_of_frequently_atTop hfreq
    refine ⟨ψ, hψ, ?_⟩
    have hcomp : v ∘ α ∘ ψ = u₂ ∘ (α ∘ ψ) := funext fun m ↦ (hv (α (ψ m))).1 (hnot m)
    rw [hcomp]
    exact A.lim_subseq u₂ x (α ∘ ψ) (hα.comp hψ) h₂

end SeqConvSpace

/-- Discrete sequential convergence space on $\mathbb{N}$: a sequence converges iff it is
eventually constant. -/
def natConvSpace : SeqConvSpace where
  carrier := ℕ
  limSet := { p | ∃ N, ∀ n ≥ N, p.fst n = p.snd }
  lim_const x := ⟨0, fun _ _ ↦ rfl⟩
  lim_unique u x y h₁ h₂ := by
    obtain ⟨N₁, h₁⟩ := h₁
    obtain ⟨N₂, h₂⟩ := h₂
    exact (h₁ (max N₁ N₂) (le_max_left _ _)).symm.trans (h₂ (max N₁ N₂) (le_max_right _ _))
  lim_subseq u x φ hφ hu := by
    obtain ⟨N, hu⟩ := hu
    exact ⟨N, fun k hk ↦ hu (φ k) (hk.trans (hφ.id_le k))⟩
  lim_eventually_eq u v x huv hu := by
    obtain ⟨N₁, huv⟩ := huv
    obtain ⟨N₂, hu⟩ := hu
    exact ⟨max N₁ N₂, fun n hn ↦ (huv n (le_of_max_le_left hn)).symm.trans
      (hu n (le_of_max_le_right hn))⟩
  lim_splice u x φ hφ hu v hv := by
    obtain ⟨N, hu⟩ := hu
    refine ⟨φ N, fun m hm ↦ ?_⟩
    by_cases hex : ∃ k, φ k = m
    · obtain ⟨k, rfl⟩ := hex
      exact ((hv (φ k)).2 k).trans (hu k (hφ.le_iff_le.mp hm))
    · push Not at hex
      exact (hv m).1 hex
  lim_urysohn u x h := by
    by_contra hnot
    change ¬ ∃ N, ∀ n ≥ N, u n = x at hnot
    push Not at hnot
    have hfreq : ∃ᶠ n in Filter.atTop, u n ≠ x := Filter.frequently_atTop.2 hnot
    obtain ⟨φ, hφ, hne⟩ := Filter.extraction_of_frequently_atTop hfreq
    obtain ⟨ψ, -, N, hN⟩ := h φ hφ
    exact hne (ψ N) (hN N le_rfl)

/-- Default inhabitant `natConvSpace` of `SeqConvSpace`. -/
instance SeqConvSpace.instInhabited : Inhabited SeqConvSpace := ⟨natConvSpace⟩

/-- Carrier of `natConvSpace` is $\mathbb{N}$. -/
@[simp, grind =] theorem natConvSpace_carrier : natConvSpace.carrier = ℕ := rfl

/-- Characterization of convergence in `natConvSpace`. -/
@[simp, grind =] theorem natConvSpace_lim_iff {u : ℕ → ℕ} {x : ℕ} :
    natConvSpace.lim u x ↔ ∃ N, ∀ n ≥ N, u n = x := Iff.rfl

/-- Exponential (continuous-convergence) object `arrowConvSpace A B` in `SeqConvSpace`, consisting
of sequentially continuous maps with continuous convergence $F_n \to f$. -/
def arrowConvSpace (A B : SeqConvSpace) : SeqConvSpace where
  carrier := { f : A.carrier → B.carrier // ∀ u x, A.lim u x → B.lim (fun n ↦ f (u n)) (f x) }
  limSet := { p | ∀ u x, A.lim u x → B.lim (fun n ↦ (p.fst n).val (u n)) (p.snd.val x) }
  lim_const f u x hu := f.property u x hu
  lim_unique F f g hf hg := Subtype.ext (funext fun x ↦
    B.lim_unique (fun n ↦ (F n).val x) (f.val x) (g.val x)
      (hf (fun _ ↦ x) x (A.lim_const x)) (hg (fun _ ↦ x) x (A.lim_const x)))
  lim_subseq F f φ hφ hF u x hu := by
    classical
    let v : ℕ → A.carrier := fun m ↦ if h : ∃ k, φ k = m then u (Classical.choose h) else x
    have hv_spec : ∀ m, ((∀ k, φ k ≠ m) → v m = x) ∧ ∀ k, v (φ k) = u k := fun m ↦
      ⟨fun hm ↦ dite_eq_right (not_exists.mpr hm), fun k ↦ by
        have hk : ∃ k', φ k' = φ k := ⟨k, rfl⟩
        dsimp only [v]
        rw [dite_eq_left hk, hφ.injective (Classical.choose_spec hk)]⟩
    have hv_lim : A.lim v x := A.lim_splice u x φ hφ hu v hv_spec
    have hcomp := B.lim_subseq (fun m ↦ (F m).val (v m)) (f.val x) φ hφ (hF v x hv_lim)
    simpa only [Function.comp_def, (hv_spec 0).2] using hcomp
  lim_eventually_eq F G f hFG hF u x hu := by
    obtain ⟨N, hFG⟩ := hFG
    exact B.lim_eventually_eq (fun n ↦ (F n).val (u n)) (fun n ↦ (G n).val (u n)) (f.val x)
      ⟨N, fun n hn ↦ by rw [hFG n hn]⟩ (hF u x hu)
  lim_splice F f φ hφ hF G hG u x hu :=
    B.lim_interleave hφ (hF (u ∘ φ) x (A.lim_subseq u x φ hφ hu)) (f.property u x hu)
      (fun m ↦ ⟨fun hm ↦ by dsimp only; rw [(hG m).1 hm],
        fun k ↦ by dsimp only; rw [(hG (φ k)).2 k]; rfl⟩)
  lim_urysohn F f h u x hu := by
    refine B.lim_urysohn (fun n ↦ (F n).val (u n)) (f.val x) fun φ hφ ↦ ?_
    obtain ⟨ψ, hψ, hlim⟩ := h φ hφ
    exact ⟨ψ, hψ, hlim (u ∘ φ ∘ ψ) x (A.lim_subseq u x (φ ∘ ψ) (hφ.comp hψ) hu)⟩

/-- Carrier of `arrowConvSpace A B`. -/
@[simp, grind =] theorem arrowConvSpace_carrier (A B : SeqConvSpace) :
    (arrowConvSpace A B).carrier =
      { f : A.carrier → B.carrier // ∀ u x, A.lim u x → B.lim (fun n ↦ f (u n)) (f x) } := rfl

/-- Characterization of convergence in `arrowConvSpace A B`. -/
@[simp, grind =] theorem arrowConvSpace_lim_iff {A B : SeqConvSpace}
    {F : ℕ → (arrowConvSpace A B).carrier} {f : (arrowConvSpace A B).carrier} :
    (arrowConvSpace A B).lim F f ↔
      ∀ u x, A.lim u x → B.lim (fun n ↦ (F n).val (u n)) (f.val x) := Iff.rfl

/-- Every function $f : \mathbb{N} \to B.\mathrm{carrier}$ out of the discrete space `natConvSpace`
is sequentially continuous. -/
def natFunToArrow {B : SeqConvSpace} (f : ℕ → B.carrier) :
    (arrowConvSpace natConvSpace B).carrier :=
  ⟨f, fun u x ⟨N, hu⟩ ↦ B.lim_eventually_eq (fun _ ↦ f x) (fun n ↦ f (u n)) (f x)
    ⟨N, fun n hn ↦ by dsimp only at hu; rw [hu n hn]⟩ (B.lim_const (f x))⟩

/-- Pointwise evaluation of `natFunToArrow`. -/
@[simp, grind =] theorem natFunToArrow_apply {B : SeqConvSpace} (f : ℕ → B.carrier) (n : ℕ) :
    (natFunToArrow f).val n = f n := rfl

/-- Continuous $\mathbf{K}$ combinator in `SeqConvSpace`. -/
def convConst (A B : SeqConvSpace) :
    (arrowConvSpace B (arrowConvSpace A B)).carrier :=
  ⟨fun x ↦ ⟨fun _ ↦ x, fun _ _ _ ↦ B.lim_const x⟩, fun _ _ h _ _ _ ↦ h⟩

/-- Evaluation of `convConst`. -/
@[simp, grind =] theorem convConst_apply {A B : SeqConvSpace} (x : B.carrier) (y : A.carrier) :
    ((convConst A B).val x).val y = x := rfl

/-- Continuous $\mathbf{S}$ combinator in `SeqConvSpace`. -/
def convSubst (A B C : SeqConvSpace) :
    (arrowConvSpace (arrowConvSpace A (arrowConvSpace B C))
      (arrowConvSpace (arrowConvSpace A B) (arrowConvSpace A C))).carrier :=
  let inner (x : (arrowConvSpace A (arrowConvSpace B C)).carrier)
      (y : (arrowConvSpace A B).carrier) : (arrowConvSpace A C).carrier :=
    ⟨fun z ↦ (x.val z).val (y.val z),
      fun u z hu ↦ x.property u z hu (fun n ↦ y.val (u n)) (y.val z) (y.property u z hu)⟩
  let mid (x : (arrowConvSpace A (arrowConvSpace B C)).carrier) :
      (arrowConvSpace (arrowConvSpace A B) (arrowConvSpace A C)).carrier :=
    ⟨inner x, fun Y y hY u z hu ↦
      x.property u z hu (fun n ↦ (Y n).val (u n)) (y.val z) (hY u z hu)⟩
  ⟨mid, fun _ _ hX Y y hY u z hu ↦ hX u z hu (fun n ↦ (Y n).val (u n)) (y.val z) (hY u z hu)⟩

/-- Evaluation of `convSubst`. -/
@[simp, grind =] theorem convSubst_apply {A B C : SeqConvSpace}
    (x : (arrowConvSpace A (arrowConvSpace B C)).carrier)
    (y : (arrowConvSpace A B).carrier) (z : A.carrier) :
    (((convSubst A B C).val x).val y).val z = (x.val z).val (y.val z) := rfl

/-- Recursive assignment of sequential convergence spaces to simple finite types `SimpleType`. -/
def convTypeSpace : SimpleType → SeqConvSpace
  | .base => natConvSpace
  | .arrow σ τ => arrowConvSpace (convTypeSpace σ) (convTypeSpace τ)

/-- Base case `convTypeSpace .base = natConvSpace`. -/
@[simp, grind =] theorem convTypeSpace_base : convTypeSpace .base = natConvSpace := rfl

/-- Arrow case `convTypeSpace (σ ⇒ τ) = arrowConvSpace (convTypeSpace σ) (convTypeSpace τ)`. -/
@[simp, grind =] theorem convTypeSpace_arrow (σ τ : SimpleType) :
    convTypeSpace (σ ⇒ τ) = arrowConvSpace (convTypeSpace σ) (convTypeSpace τ) := rfl

end SequentialConvergenceSpaces

section ContinuousTypeStructure
namespace TypeStructure

/-- The continuous-functional `TypeStructure` over `SimpleType` built from `convTypeSpace`. -/
def continuous : TypeStructure where
  natCarrier := ℕ
  expArith := instExpArithNat
  carrier σ := (convTypeSpace σ).carrier
  natEquiv := Equiv.refl ℕ
  app f x := f.val x
  app_injective h := Subtype.ext h

/-- Ground carrier of `TypeStructure.continuous` is $\mathbb{N}$. -/
@[simp, grind =] theorem continuous_natCarrier : continuous.natCarrier = ℕ := rfl

/-- Carrier of `TypeStructure.continuous` at `σ : SimpleType`. -/
@[simp, grind =] theorem continuous_carrier (σ : SimpleType) :
    continuous.carrier σ = (convTypeSpace σ).carrier := rfl

/-- Embedding `continuous.ofNat` is the identity on $\mathbb{N}$. -/
@[simp, grind =] theorem continuous_ofNat (n : ℕ) :
    continuous.ofNat n = (n : continuous.carrier .base) := rfl

/-- Projection `continuous.toNat` is the identity on $\mathbb{N}$. -/
@[simp, grind =] theorem continuous_toNat (n : continuous.carrier .base) :
    continuous.toNat n = (n : ℕ) := rfl

/-- Standard numeral embedding `continuous.evalNat` is the identity on $\mathbb{N}$. -/
@[simp, grind =] theorem continuous_evalNat (n : ℕ) :
    continuous.evalNat n = (n : continuous.carrier .base) := rfl

/-- Application in `TypeStructure.continuous`. -/
@[simp, grind =] theorem continuous_app {σ τ : SimpleType}
    (f : continuous.carrier (σ ⇒ τ)) (x : continuous.carrier σ) :
    continuous.app f x = f.val x := rfl

/-- Type-$1$ evaluation `continuous.evalNat1` at `x : ℕ`. -/
@[simp, grind =] theorem continuous_evalNat1 (f : continuous.carrier (.base ⇒ .base)) (x : ℕ) :
    continuous.evalNat1 f x = (f.val : ℕ → ℕ) x := rfl

/-- Type-$2$ evaluation `continuous.evalApp2` at `f`. -/
@[simp, grind =] theorem continuous_evalApp2
    (G : continuous.carrier ((.base ⇒ .base) ⇒ .base)) (f : continuous.carrier (.base ⇒ .base)) :
    continuous.evalApp2 G f = (G.val f : ℕ) := rfl

/-- Parameterized type-$2$ evaluation `continuous.evalApp2Fun` at `f`. -/
@[simp, grind =] theorem continuous_evalApp2Fun
    (Y : continuous.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base))
    (f : continuous.carrier (.base ⇒ .base)) :
    continuous.evalApp2Fun Y f = Y.val f := rfl

/-- The second-order $\omega$-model projection of `TypeStructure.continuous` is all of
$\mathcal{P}(\mathbb{N})$. -/
@[simp, grind =] theorem continuous_omegaModel : continuous.omegaModel = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun X ↦ continuous.mem_omegaModel_iff.mpr ?_
  let X' : Set ℕ := X
  let χ : ℕ → ℕ := fun n ↦ if n ∈ X' then 1 else 0
  refine ⟨natFunToArrow (B := natConvSpace) χ, fun n ↦ ?_⟩
  let n' : ℕ := n
  change n' ∈ X' ↔ χ n' = 1
  by_cases hn : n' ∈ X' <;> simp [χ, hn]

/-- `TypeStructure.continuous` satisfies combinatory completeness `HasCombinators`. -/
theorem continuous_hasCombinators : continuous.HasCombinators :=
  ⟨fun σ τ ↦ ⟨convConst (convTypeSpace τ) (convTypeSpace σ), fun _ _ ↦ rfl⟩,
   fun σ τ ρ ↦ ⟨convSubst (convTypeSpace σ) (convTypeSpace τ) (convTypeSpace ρ),
     fun _ _ _ ↦ rfl⟩⟩

/-- `TypeStructure.continuous` satisfies primitive-recursive arithmetic `HasArithOps`. -/
theorem continuous_hasArithOps : continuous.HasArithOps := by
  classical
  let eqF : ℕ → ℕ → ℕ := fun x y ↦ if x = y then 1 else 0
  let leF : ℕ → ℕ → ℕ := fun x y ↦ if x ≤ y then 1 else 0
  let recAt : ℕ → (convTypeSpace (.base ⇒ .base ⇒ .base)).carrier →
      (convTypeSpace (.base ⇒ .base)).carrier := fun z step ↦
    natFunToArrow (B := natConvSpace) fun n ↦
      Nat.rec z (fun k y ↦ ((step.val (k : natConvSpace.carrier)).val
        (y : natConvSpace.carrier) : ℕ)) n
  have hrec_step_cont (z : ℕ) :
      ∀ STEP step, (convTypeSpace (.base ⇒ .base ⇒ .base)).lim STEP step →
        (convTypeSpace (.base ⇒ .base)).lim (fun m ↦ recAt z (STEP m)) (recAt z step) := by
    intro STEP step hSTEP u n hu
    obtain ⟨N, hu⟩ := hu
    have hfixed : ∀ m : ℕ, natConvSpace.lim
        (fun k ↦ ((recAt z (STEP k)).val (m : natConvSpace.carrier) : ℕ))
        ((recAt z step).val (m : natConvSpace.carrier) : ℕ) := by
      intro m
      induction m with
      | zero => exact natConvSpace.lim_const z
      | succ m ih =>
        obtain ⟨K₁, hK₁⟩ := ih
        let m₀ : (convTypeSpace .base).carrier := m
        let y₀ : (convTypeSpace .base).carrier := (recAt z step).val m₀
        obtain ⟨K₂, hK₂⟩ := hSTEP (fun _ ↦ m₀) m₀ (natConvSpace.lim_const m₀)
          (fun _ ↦ y₀) y₀ (natConvSpace.lim_const y₀)
        refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
        have hk₁ : ((recAt z (STEP k)).val m₀ : ℕ) = (y₀ : ℕ) := hK₁ k (le_of_max_le_left hk)
        have hk₂ : ((STEP k).val m₀).val y₀ = (step.val m₀).val y₀ := hK₂ k (le_of_max_le_right hk)
        change ((STEP k).val m₀).val ((recAt z (STEP k)).val m₀) = (step.val m₀).val y₀
        have hk₁' : (recAt z (STEP k)).val m₀ = y₀ := hk₁
        rw [hk₁', hk₂]
    obtain ⟨K, hK⟩ := hfixed (n : ℕ)
    refine ⟨max N K, fun k hk ↦ ?_⟩
    have huk : u k = n := hu k (le_of_max_le_left hk)
    have hstep_k : ((recAt z (STEP k)).val n : ℕ) = ((recAt z step).val n : ℕ) :=
      hK k (le_of_max_le_right hk)
    exact (congrArg (recAt z (STEP k)).val huk).trans hstep_k
  let recOp : continuous.carrier (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base) :=
    natFunToArrow (B := convTypeSpace ((.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base))
      fun z ↦ ⟨recAt z, hrec_step_cont z⟩
  refine ⟨⟨(0 : ℕ), rfl⟩, ⟨(1 : ℕ), rfl⟩,
    ⟨natFunToArrow (B := convTypeSpace (.base ⇒ .base))
      (fun x : ℕ ↦ natFunToArrow (B := natConvSpace) fun y : ℕ ↦ (x + y : ℕ)), fun _ _ ↦ rfl⟩,
    ⟨natFunToArrow (B := convTypeSpace (.base ⇒ .base))
      (fun x : ℕ ↦ natFunToArrow (B := natConvSpace) fun y : ℕ ↦ (x * y : ℕ)), fun _ _ ↦ rfl⟩,
    ⟨natFunToArrow (B := natConvSpace) (fun n : ℕ ↦ (2 : ℕ) ^ n), fun _ ↦ rfl⟩,
    ⟨natFunToArrow (B := convTypeSpace (.base ⇒ .base))
      (fun x : ℕ ↦ natFunToArrow (B := natConvSpace) (eqF x)), fun x y ↦ ?_⟩,
    ⟨natFunToArrow (B := convTypeSpace (.base ⇒ .base))
      (fun x : ℕ ↦ natFunToArrow (B := natConvSpace) (leF x)), fun x y ↦ ?_⟩,
    ⟨recOp, fun z step ↦ ⟨rfl, fun _ ↦ rfl⟩⟩⟩
  · let x' : ℕ := x
    let y' : ℕ := y
    change eqF x' y' ≤ 1 ∧ (eqF x' y' = 1 ↔ x' = y')
    dsimp only [eqF]
    split_ifs with h <;> simp [h]
  · let x' : ℕ := x
    let y' : ℕ := y
    change leF x' y' ≤ 1 ∧ (leF x' y' = 1 ↔ x' ≤ y')
    dsimp only [leF]
    split_ifs with h <;> simp [h]

/-- `TypeStructure.continuous` models $\mathsf{QF\text{-}IA}$. -/
theorem continuous_modelsQFIA : continuous.ModelsQFIA := fun P h0 hstep n ↦ by
  let P' : ℕ → ℕ := fun k ↦ (P.val (k : natConvSpace.carrier) : ℕ)
  change P' n = 0
  induction (n : ℕ) with
  | zero => exact h0
  | succ k ih => exact hstep k ih

/-- `TypeStructure.continuous` models $\mathsf{QF\text{-}AC}^{1,0}$. -/
theorem continuous_modelsQFAC10 : continuous.ModelsQFAC10 := by
  classical
  intro P htot
  let Y₀ : continuous.carrier (.base ⇒ .base) → ℕ := fun f ↦ Nat.find (htot f)
  let evalFn : continuous.carrier (.base ⇒ .base) → ℕ → ℕ :=
    fun g m ↦ (P.val g).val (m : natConvSpace.carrier)
  have hY₀_cont : ∀ F f, (convTypeSpace (.base ⇒ .base)).lim F f →
      natConvSpace.lim (fun k ↦ (Y₀ (F k) : natConvSpace.carrier))
        (Y₀ f : natConvSpace.carrier) := by
    intro F f hF
    let N := Y₀ f
    have hP_lim : (convTypeSpace (.base ⇒ .base)).lim (fun k ↦ P.val (F k)) (P.val f) :=
      P.property F f hF
    have hstab : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ m ≤ M, evalFn (F k) m = evalFn f m := by
      intro M
      induction M with
      | zero =>
        let z₀ : (convTypeSpace .base).carrier := (0 : ℕ)
        obtain ⟨K, hK⟩ := hP_lim (fun _ ↦ z₀) z₀ (natConvSpace.lim_const z₀)
        exact ⟨K, fun k hk m hm ↦ by obtain rfl : m = 0 := Nat.le_zero.mp hm; exact hK k hk⟩
      | succ M ih =>
        obtain ⟨K₁, hK₁⟩ := ih
        let m₁ : (convTypeSpace .base).carrier := (M + 1 : ℕ)
        obtain ⟨K₂, hK₂⟩ := hP_lim (fun _ ↦ m₁) m₁ (natConvSpace.lim_const m₁)
        refine ⟨max K₁ K₂, fun k hk m hm ↦ ?_⟩
        rcases Nat.le_succ_iff.mp hm with hm_le | rfl
        · exact hK₁ k (le_of_max_le_left hk) m hm_le
        · exact hK₂ k (le_of_max_le_right hk)
    obtain ⟨K, hK⟩ := hstab N
    refine ⟨K, fun k hk ↦ ?_⟩
    have hkN : continuous.evalNat1 (continuous.app P (F k)) N = 0 := by
      change evalFn (F k) N = (0 : ℕ)
      rw [hK k hk N le_rfl]
      exact Nat.find_spec (htot f)
    have hle : Y₀ (F k) ≤ N := Nat.find_min' (htot (F k)) hkN
    have hge : N ≤ Y₀ (F k) := by
      by_contra! hlt
      have hk_spec : continuous.evalNat1 (continuous.app P (F k)) (Y₀ (F k)) = 0 :=
        Nat.find_spec (htot (F k))
      have hf_lt : continuous.evalNat1 (continuous.app P f) (Y₀ (F k)) = 0 := by
        change evalFn f (Y₀ (F k)) = (0 : ℕ)
        rw [← hK k hk (Y₀ (F k)) hlt.le]
        exact hk_spec
      exact Nat.find_min (htot f) hlt hf_lt
    exact le_antisymm hle hge
  refine ⟨⟨Y₀, hY₀_cont⟩, fun f ↦ ?_⟩
  exact Nat.find_spec (htot f)

/-- `TypeStructure.continuous` models $\mathsf{RCA}_0^\omega$. -/
theorem continuous_isRCA0Omega : continuous.IsRCA0Omega :=
  ⟨continuous_hasCombinators, continuous_hasArithOps, continuous_modelsQFIA,
    continuous_modelsQFAC10, by
      rw [continuous_omegaModel]
      change ModelsISigma 1 ℕ Set.univ
      exact modelsISigma_nat 1 Set.univ⟩

/-- The induced second-order structure `(continuous.natCarrier, continuous.omegaModel)` models
$\mathsf{RCA}_0$. -/
theorem continuous_modelsRCA0 : ModelsRCA0 continuous.natCarrier continuous.omegaModel :=
  continuous_isRCA0Omega.modelsRCA0

end TypeStructure
end ContinuousTypeStructure

section ContinuityAndUniformModulus
namespace TypeStructure

/-- Convergence in `convTypeSpace (.base ⇒ .base)` coincides with pointwise eventual equality on
$\mathbb{N} \to \mathbb{N}$. -/
theorem convTypeSpace_base_arrow_lim_iff
    {F : ℕ → continuous.carrier (.base ⇒ .base)} {f : continuous.carrier (.base ⇒ .base)} :
    (convTypeSpace (.base ⇒ .base)).lim F f ↔
      ∀ x : ℕ, ∃ K : ℕ, ∀ k ≥ K, (F k).val (x : natConvSpace.carrier) =
        f.val (x : natConvSpace.carrier) := by
  refine ⟨fun hF x ↦ ?_, fun hpw u x hu ↦ ?_⟩
  · let x₀ : (convTypeSpace .base).carrier := x
    exact hF (fun _ ↦ x₀) x₀ (natConvSpace.lim_const x₀)
  · obtain ⟨N, hu⟩ := hu
    obtain ⟨K, hK⟩ := hpw x
    refine ⟨max N K, fun k hk ↦ ?_⟩
    have huk : u k = x := hu k (le_of_max_le_left hk)
    exact (congrArg (F k).val huk).trans (hK k (le_of_max_le_right hk))

private def fin2ToBinSeq (α : ℕ → Fin 2) : continuous.carrier (.base ⇒ .base) :=
  natFunToArrow (B := natConvSpace) fun n ↦ ((α n).val : natConvSpace.carrier)

private def binSeqToFin2 (f : continuous.carrier (.base ⇒ .base))
    (hf : continuous.IsBinSeq f) : ℕ → Fin 2 :=
  fun n ↦ ⟨(f.val (n : natConvSpace.carrier) : ℕ), Nat.lt_succ_of_le (hf n)⟩

private theorem isBinSeq_fin2ToBinSeq (α : ℕ → Fin 2) :
    continuous.IsBinSeq (fin2ToBinSeq α) := fun n ↦ by
  change (α n).val ≤ 1
  exact Nat.le_of_lt_succ (α n).isLt

private theorem fin2ToBinSeq_binSeqToFin2 {f : continuous.carrier (.base ⇒ .base)}
    (hf : continuous.IsBinSeq f) : fin2ToBinSeq (binSeqToFin2 f hf) = f :=
  Subtype.ext (funext fun _ ↦ rfl)

private theorem convTypeSpace_lim_fin2ToBinSeq_of_tendsto {αs : ℕ → ℕ → Fin 2} {α : ℕ → Fin 2}
    (hlim : Filter.Tendsto αs Filter.atTop (nhds α)) :
    (convTypeSpace (.base ⇒ .base)).lim (fun k ↦ fin2ToBinSeq (αs k)) (fin2ToBinSeq α) := by
  rw [convTypeSpace_base_arrow_lim_iff]
  intro i
  have hi : Filter.Tendsto (fun k ↦ αs k i) Filter.atTop (nhds (α i)) :=
    (tendsto_pi_nhds.mp hlim) i
  rw [nhds_discrete, Filter.tendsto_pure] at hi
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hi
  exact ⟨K, fun k hk ↦ congrArg Fin.val (hK k hk)⟩

/-- Every continuous type-$2$ functional `F` in `TypeStructure.continuous` admits a uniform
modulus of continuity on binary sequences `continuous.IsBinSeq`. -/
theorem exists_binModulus (F : continuous.carrier ((.base ⇒ .base) ⇒ .base)) :
    ∃ N : ℕ, ∀ f g : continuous.carrier (.base ⇒ .base),
      continuous.IsBinSeq f → continuous.IsBinSeq g →
      (∀ i < N, continuous.evalNat1 f i = continuous.evalNat1 g i) →
      continuous.app F f = continuous.app F g := by
  classical
  by_contra hnot
  push Not at hnot
  choose f g hf hg hagree hne using hnot
  let α : ℕ → ℕ → Fin 2 := fun k ↦ binSeqToFin2 (f k) (hf k)
  let β : ℕ → ℕ → Fin 2 := fun k ↦ binSeqToFin2 (g k) (hg k)
  obtain ⟨γ, φ, hφ, hα⟩ := CompactSpace.tendsto_subseq α
  have hβ_lim : (convTypeSpace (.base ⇒ .base)).lim
      (fun k ↦ g (φ k)) (fin2ToBinSeq γ) := by
    rw [convTypeSpace_base_arrow_lim_iff]
    intro i
    have hi := (tendsto_pi_nhds.mp hα) i
    rw [nhds_discrete, Filter.tendsto_pure] at hi
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hi
    refine ⟨max K (i + 1), fun k hk ↦ ?_⟩
    have hki : i < φ k := (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_of_max_le_right hk)).trans_le
      (hφ.id_le k)
    have hfg : (g (φ k)).val (i : natConvSpace.carrier) =
        (f (φ k)).val (i : natConvSpace.carrier) :=
      (hagree (φ k) i hki).symm
    have hfi : (f (φ k)).val (i : natConvSpace.carrier) = (γ i).val :=
      congrArg Fin.val (hK k (le_of_max_le_left hk))
    exact hfg.trans hfi
  have hα_lim : (convTypeSpace (.base ⇒ .base)).lim
      (fun k ↦ f (φ k)) (fin2ToBinSeq γ) := by
    have hα_eq : (fun k ↦ fin2ToBinSeq ((α ∘ φ) k)) = (fun k ↦ f (φ k)) :=
      funext fun k ↦ fin2ToBinSeq_binSeqToFin2 (hf (φ k))
    rw [← hα_eq]
    exact convTypeSpace_lim_fin2ToBinSeq_of_tendsto hα
  obtain ⟨M₁, hM₁⟩ := F.property (fun k ↦ f (φ k)) (fin2ToBinSeq γ) hα_lim
  obtain ⟨M₂, hM₂⟩ := F.property (fun k ↦ g (φ k)) (fin2ToBinSeq γ) hβ_lim
  let k := max M₁ M₂
  have h1 : F.val (f (φ k)) = F.val (fin2ToBinSeq γ) := hM₁ k (le_max_left _ _)
  have h2 : F.val (g (φ k)) = F.val (fin2ToBinSeq γ) := hM₂ k (le_max_right _ _)
  exact hne (φ k) (h1.trans h2.symm)

/-- Least uniform modulus of continuity `mucFunctional F` of a continuous type-$2$ functional `F`
on Cantor space in `TypeStructure.continuous`. -/
noncomputable def mucFunctional (F : continuous.carrier ((.base ⇒ .base) ⇒ .base)) : ℕ := by
  classical exact Nat.find (exists_binModulus F)

/-- Definitional unfolding of `mucFunctional`. -/
theorem mucFunctional_def (F : continuous.carrier ((.base ⇒ .base) ⇒ .base)) :
    mucFunctional F = @Nat.find _ (Classical.decPred _) (exists_binModulus F) := rfl

/-- `mucFunctional F` is a valid uniform modulus of continuity for `F` on binary sequences. -/
theorem mucFunctional_spec (F : continuous.carrier ((.base ⇒ .base) ⇒ .base))
    {f g : continuous.carrier (.base ⇒ .base)} (hf : continuous.IsBinSeq f)
    (hg : continuous.IsBinSeq g)
    (hagree : ∀ i < mucFunctional F, continuous.evalNat1 f i = continuous.evalNat1 g i) :
    continuous.app F f = continuous.app F g := by
  classical exact Nat.find_spec (exists_binModulus F) f g hf hg hagree

/-- Minimality of `mucFunctional F`: every `n < mucFunctional F` fails to be a uniform modulus
on binary sequences. -/
theorem exists_counterexample_of_lt_mucFunctional
    (F : continuous.carrier ((.base ⇒ .base) ⇒ .base)) {n : ℕ} (hn : n < mucFunctional F) :
    ∃ f g : continuous.carrier (.base ⇒ .base),
      continuous.IsBinSeq f ∧ continuous.IsBinSeq g ∧
      (∀ i < n, continuous.evalNat1 f i = continuous.evalNat1 g i) ∧
      continuous.app F f ≠ continuous.app F g := by
  classical
  have hmin := Nat.find_min (exists_binModulus F) hn
  push Not at hmin
  exact hmin

/-- `mucFunctional` is sequentially continuous on `(convTypeSpace ((.base ⇒ .base) ⇒ .base))`. -/
theorem continuous_mucFunctional :
    ∀ Fseq F, (convTypeSpace ((.base ⇒ .base) ⇒ .base)).lim Fseq F →
      natConvSpace.lim (fun k ↦ (mucFunctional (Fseq k) : natConvSpace.carrier))
        (mucFunctional F : natConvSpace.carrier) := by
  classical
  intro Fseq F hF
  set N := mucFunctional F
  by_contra hnot
  rw [natConvSpace_lim_iff] at hnot
  push Not at hnot
  by_cases hgt : ∀ K : ℕ, ∃ k ≥ K, N < mucFunctional (Fseq k)
  · have hfreq : ∃ᶠ k in Filter.atTop, N < mucFunctional (Fseq k) := Filter.frequently_atTop.2 hgt
    obtain ⟨φ, hφ, hφ_gt⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose f g hf hg hagree hne using fun k ↦
      exists_counterexample_of_lt_mucFunctional (Fseq (φ k)) (hφ_gt k)
    let α₀ : ℕ → ℕ → Fin 2 := fun k ↦ binSeqToFin2 (f k) (hf k)
    let β₀ : ℕ → ℕ → Fin 2 := fun k ↦ binSeqToFin2 (g k) (hg k)
    obtain ⟨α, θ₁, hθ₁, hα₁⟩ := CompactSpace.tendsto_subseq α₀
    obtain ⟨β, θ₂, hθ₂, hβ₂⟩ := CompactSpace.tendsto_subseq (β₀ ∘ θ₁)
    let θ := θ₁ ∘ θ₂
    have hθ : StrictMono θ := hθ₁.comp hθ₂
    have hα_lim : Filter.Tendsto (α₀ ∘ θ) Filter.atTop (nhds α) := hα₁.comp hθ₂.tendsto_atTop
    have hβ_lim : Filter.Tendsto (β₀ ∘ θ) Filter.atTop (nhds β) := hβ₂
    have hagree_lim : ∀ i < N,
        continuous.evalNat1 (fin2ToBinSeq α) i = continuous.evalNat1 (fin2ToBinSeq β) i := by
      intro i hi
      have hiα := (tendsto_pi_nhds.mp hα_lim) i
      have hiβ := (tendsto_pi_nhds.mp hβ_lim) i
      rw [nhds_discrete, Filter.tendsto_pure] at hiα hiβ
      obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hiα
      obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp hiβ
      let k := max K₁ K₂
      have heq_α : α₀ (θ k) i = α i := hK₁ k (le_max_left _ _)
      have heq_β : β₀ (θ k) i = β i := hK₂ k (le_max_right _ _)
      have hfg_i : (f (θ k)).val (i : natConvSpace.carrier) =
          (g (θ k)).val (i : natConvSpace.carrier) := hagree (θ k) i hi
      change (α i).val = (β i).val
      rw [← heq_α, ← heq_β]
      exact hfg_i
    have hF_eq : F.val (fin2ToBinSeq α) = F.val (fin2ToBinSeq β) :=
      mucFunctional_spec F (isBinSeq_fin2ToBinSeq α) (isBinSeq_fin2ToBinSeq β) hagree_lim
    have hFsub : (convTypeSpace ((.base ⇒ .base) ⇒ .base)).lim (fun k ↦ Fseq (φ (θ k))) F :=
      (convTypeSpace ((.base ⇒ .base) ⇒ .base)).lim_subseq Fseq F (φ ∘ θ) (hφ.comp hθ) hF
    have hf_conv : (convTypeSpace (.base ⇒ .base)).lim
        (fun k ↦ f (θ k)) (fin2ToBinSeq α) := by
      have h_eq : (fun k ↦ fin2ToBinSeq ((α₀ ∘ θ) k)) = (fun k ↦ f (θ k)) :=
        funext fun k ↦ fin2ToBinSeq_binSeqToFin2 (hf (θ k))
      rw [← h_eq]
      exact convTypeSpace_lim_fin2ToBinSeq_of_tendsto hα_lim
    have hg_conv : (convTypeSpace (.base ⇒ .base)).lim
        (fun k ↦ g (θ k)) (fin2ToBinSeq β) := by
      have h_eq : (fun k ↦ fin2ToBinSeq ((β₀ ∘ θ) k)) = (fun k ↦ g (θ k)) :=
        funext fun k ↦ fin2ToBinSeq_binSeqToFin2 (hg (θ k))
      rw [← h_eq]
      exact convTypeSpace_lim_fin2ToBinSeq_of_tendsto hβ_lim
    obtain ⟨M₁, hM₁⟩ := hFsub (fun k ↦ f (θ k)) (fin2ToBinSeq α) hf_conv
    obtain ⟨M₂, hM₂⟩ := hFsub (fun k ↦ g (θ k)) (fin2ToBinSeq β) hg_conv
    let k := max M₁ M₂
    have h1 := hM₁ k (le_max_left _ _)
    have h2 := hM₂ k (le_max_right _ _)
    exact hne (θ k) (h1.trans (hF_eq.trans h2.symm))
  · push Not at hgt
    obtain ⟨K₀, hK₀⟩ := hgt
    have hN_pos : 0 < N := by
      obtain ⟨k, hk, hk_ne⟩ := hnot K₀
      have hk_le : mucFunctional (Fseq k) ≤ N := hK₀ k hk
      omega
    obtain ⟨f, g, hf, hg, hagree, hne⟩ :=
      exists_counterexample_of_lt_mucFunctional F (Nat.sub_lt hN_pos zero_lt_one)
    obtain ⟨K₁, hK₁⟩ := hF (fun _ ↦ f) f ((convTypeSpace (.base ⇒ .base)).lim_const f)
    obtain ⟨K₂, hK₂⟩ := hF (fun _ ↦ g) g ((convTypeSpace (.base ⇒ .base)).lim_const g)
    obtain ⟨k, hk, hk_ne⟩ := hnot (max K₀ (max K₁ K₂))
    have hk_le : mucFunctional (Fseq k) ≤ N - 1 := by
      have hk_bd := hK₀ k (le_trans (le_max_left _ _) hk)
      omega
    have hFseq_eq : (Fseq k).val f = (Fseq k).val g :=
      mucFunctional_spec (Fseq k) hf hg fun i hi ↦ hagree i (lt_of_lt_of_le hi hk_le)
    have hf_eq : (Fseq k).val f = F.val f :=
      hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
    have hg_eq : (Fseq k).val g = F.val g :=
      hK₂ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    exact hne (hf_eq.symm.trans (hFseq_eq.trans hg_eq))

/-- `TypeStructure.continuous` models the uniform modulus of continuity principle
($\mathsf{MUC}$) on Cantor space. -/
theorem continuous_modelsMUC : continuous.ModelsMUC := by
  refine ⟨⟨mucFunctional, continuous_mucFunctional⟩, fun F f g hf hg hagree ↦ ?_⟩
  exact mucFunctional_spec F hf hg hagree

private lemma eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (by simpa using ExpArith.add_one_le_iff.mpr hpos)) hne

/-- Over `HasCombinators` and `HasArithOps`, uniform modulus of continuity ($\mathsf{MUC}$)
refutes Kleene's $(\exists^2)$. -/
theorem ModelsMUC.not_modelsExists2 {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hMUC : M.ModelsMUC) : ¬ M.ModelsExists2 := by
  intro hEx
  obtain ⟨Φ, hΦ⟩ := hMUC
  obtain ⟨E, hE_le, hE_zero⟩ := hEx
  obtain ⟨K0, hK0⟩ := hC.1 .base .base
  obtain ⟨K1, hK1⟩ := hC.1 (.base ⇒ .base) .base
  obtain ⟨S0, hS0⟩ := hC.2 .base .base .base
  obtain ⟨eqInd, heqInd⟩ := hA.2.2.2.2.2.1
  let N := M.toNat (M.app Φ E)
  let f : M.carrier (.base ⇒ .base) := M.app K0 (M.ofNat 1)
  let notZ : M.carrier (.base ⇒ .base) := M.app eqInd (M.ofNat 0)
  let eqN : M.carrier (.base ⇒ .base) := M.app eqInd (M.ofNat N)
  let g : M.carrier (.base ⇒ .base) := M.app (M.app S0 (M.app K1 notZ)) eqN
  have hf_bin : M.IsBinSeq f := fun x ↦ by
    rw [M.evalNat1_def, hK0, M.toNat_ofNat]
  have hf_val : ∀ x : M.natCarrier, M.evalNat1 f x = 1 := fun x ↦ by
    rw [M.evalNat1_def, hK0, M.toNat_ofNat]
  have heqN_spec : ∀ x : M.natCarrier,
      M.evalNat1 eqN x ≤ 1 ∧ (M.evalNat1 eqN x = 1 ↔ N = x) := fun x ↦ by
    simpa only [TypeStructure.evalNat1_def, eqN] using heqInd N x
  have hnotZ_spec : ∀ y : M.natCarrier,
      M.evalNat1 notZ y ≤ 1 ∧ (M.evalNat1 notZ y = 1 ↔ 0 = y) := fun y ↦ by
    simpa only [TypeStructure.evalNat1_def, notZ] using heqInd 0 y
  have hg_eval : ∀ x : M.natCarrier,
      M.evalNat1 g x = M.evalNat1 notZ (M.evalNat1 eqN x) := fun x ↦ by
    simp only [g, TypeStructure.evalNat1_def, hS0, hK1, TypeStructure.ofNat_toNat]
  have hg_bin : M.IsBinSeq g := fun x ↦ by
    rw [hg_eval]; exact (hnotZ_spec _).1
  have hg_one_iff : ∀ x : M.natCarrier, M.evalNat1 g x = 1 ↔ x ≠ N := fun x ↦ by
    rw [hg_eval, (hnotZ_spec _).2]
    refine ⟨fun h0 hxeq ↦ ?_, fun hne ↦ ?_⟩
    · have heq1 : M.evalNat1 eqN x = 1 := (heqN_spec x).2.mpr hxeq.symm
      rw [← h0] at heq1; exact zero_ne_one heq1
    · exact eq_zero_of_le_one_of_ne_one (heqN_spec x).1
        (fun h1 ↦ hne ((heqN_spec x).2.mp h1).symm) |>.symm
  have hagree : ∀ i < N, M.evalNat1 f i = M.evalNat1 g i := fun i hi ↦ by
    rw [hf_val i, (hg_one_iff i).mpr (ne_of_lt hi)]
  have happ : M.app E f = M.app E g := hΦ E f g hf_bin hg_bin hagree
  have heval_eq : M.evalApp2 E f = M.evalApp2 E g := by
    rw [TypeStructure.evalApp2_def, TypeStructure.evalApp2_def, happ]
  have hg_zero : M.evalApp2 E g = 0 := by
    refine (hE_zero g).mpr ⟨N, ?_⟩
    by_contra hnz
    have hpos : 0 < M.evalNat1 g N := lt_of_le_of_ne zero_le (Ne.symm hnz)
    have h1 : M.evalNat1 g N = 1 :=
      le_antisymm (hg_bin N) (by simpa using ExpArith.add_one_le_iff.mpr hpos)
    exact ((hg_one_iff N).mp h1) rfl
  have hf_zero : M.evalApp2 E f = 0 := heval_eq.trans hg_zero
  obtain ⟨n, hn⟩ := (hE_zero f).mp hf_zero
  rw [hf_val n] at hn
  exact one_ne_zero hn

/-- Over `HasCombinators` and `HasArithOps`, uniform modulus of continuity ($\mathsf{MUC}$)
refutes $\mathsf{C}_{\mathrm{inj}}$. -/
theorem ModelsMUC.not_modelsCInj {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) (hMUC : M.ModelsMUC) : ¬ M.ModelsCInj := by
  intro hInj
  obtain ⟨Φ, hΦ⟩ := hMUC
  obtain ⟨C, hCinj⟩ := hInj
  obtain ⟨K0, hK0⟩ := hC.1 .base .base
  obtain ⟨eqInd, heqInd⟩ := hA.2.2.2.2.2.1
  let N := M.toNat (M.app Φ C)
  let f : M.carrier (.base ⇒ .base) := M.app K0 (M.ofNat 0)
  let g : M.carrier (.base ⇒ .base) := M.app eqInd (M.ofNat N)
  have hf_val : ∀ x : M.natCarrier, M.evalNat1 f x = 0 := fun x ↦ by
    rw [M.evalNat1_def, hK0, M.toNat_ofNat]
  have hf_bin : M.IsBinSeq f := fun x ↦ by rw [hf_val x]; exact zero_le
  have hg_spec : ∀ x : M.natCarrier,
      M.evalNat1 g x ≤ 1 ∧ (M.evalNat1 g x = 1 ↔ N = x) := fun x ↦ by
    simpa only [TypeStructure.evalNat1_def, g] using heqInd N x
  have hg_bin : M.IsBinSeq g := fun x ↦ (hg_spec x).1
  have hagree : ∀ i < N, M.evalNat1 f i = M.evalNat1 g i := fun i hi ↦ by
    rw [hf_val i]
    exact (eq_zero_of_le_one_of_ne_one (hg_bin i)
      (fun h1 ↦ (ne_of_lt hi) ((hg_spec i).2.mp h1).symm)).symm
  have hfg : f = g := hCinj f g hf_bin hg_bin (hΦ C f g hf_bin hg_bin hagree)
  have heqN : M.evalNat1 f N = M.evalNat1 g N := congrArg (fun h ↦ M.evalNat1 h N) hfg
  rw [hf_val N, (hg_spec N).2.mpr rfl] at heqN
  exact zero_ne_one heqN

/-- `TypeStructure.continuous` refutes Kleene's $(\exists^2)$. -/
theorem continuous_not_modelsExists2 : ¬ continuous.ModelsExists2 :=
  ModelsMUC.not_modelsExists2 continuous_hasCombinators continuous_hasArithOps continuous_modelsMUC

/-- `TypeStructure.continuous` refutes $\mathsf{ACA}_0^\omega$. -/
theorem continuous_not_isACA0Omega : ¬ continuous.IsACA0Omega :=
  fun h ↦ continuous_not_modelsExists2 h.2.1

/-- `TypeStructure.continuous` refutes $(\mu_0)$. -/
theorem continuous_not_modelsMu0 : ¬ continuous.ModelsMu0 :=
  fun h ↦
    continuous_not_modelsExists2 (h.modelsExists2 continuous_hasCombinators continuous_hasArithOps)

/-- `TypeStructure.continuous` refutes Feferman's $(\mu)$. -/
theorem continuous_not_modelsMu : ¬ continuous.ModelsMu :=
  fun h ↦ continuous_not_modelsMu0 h.modelsMu0

/-- `TypeStructure.continuous` refutes $\mathsf{C}_{\mathrm{inj}}$. -/
theorem continuous_not_modelsCInj : ¬ continuous.ModelsCInj :=
  ModelsMUC.not_modelsCInj continuous_hasCombinators continuous_hasArithOps continuous_modelsMUC

/-- `TypeStructure.continuous` refutes $\mathsf{C}_{\mathrm{bij}}$. -/
theorem continuous_not_modelsCBij : ¬ continuous.ModelsCBij :=
  fun h ↦ continuous_not_modelsCInj h.modelsCInj

/-- `TypeStructure.continuous` refutes $\mathsf{C}_{\mathrm{enum}}$. -/
theorem continuous_not_modelsCEnum : ¬ continuous.ModelsCEnum :=
  continuous_isRCA0Omega.not_modelsCEnum

/-- `TypeStructure.continuous` is distinct from the full set-theoretic structure
`TypeStructure.full`. -/
theorem continuous_ne_full : continuous ≠ full :=
  fun h ↦ not_modelsMUC_full (h ▸ continuous_modelsMUC)

/-- Summary separation theorem for `TypeStructure.continuous`: it models $\mathsf{RCA}_0^\omega$
(and hence $\mathsf{RCA}_0$ on $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$) and $(\mathsf{MUC})$,
while refuting $(\exists^2)$, $(\mu_0)$, $(\mu)$, $\mathsf{ACA}_0^\omega$,
$\mathsf{C}_{\mathrm{inj}}$, $\mathsf{C}_{\mathrm{bij}}$, and $\mathsf{C}_{\mathrm{enum}}$. -/
theorem continuous_separation :
    continuous.IsRCA0Omega ∧ ModelsRCA0 continuous.natCarrier continuous.omegaModel ∧
      continuous.ModelsMUC ∧ ¬ continuous.ModelsExists2 ∧ ¬ continuous.ModelsMu0 ∧
      ¬ continuous.ModelsMu ∧ ¬ continuous.IsACA0Omega ∧ ¬ continuous.ModelsCInj ∧
      ¬ continuous.ModelsCBij ∧ ¬ continuous.ModelsCEnum :=
  ⟨continuous_isRCA0Omega, continuous_modelsRCA0, continuous_modelsMUC,
    continuous_not_modelsExists2, continuous_not_modelsMu0, continuous_not_modelsMu,
    continuous_not_isACA0Omega, continuous_not_modelsCInj, continuous_not_modelsCBij,
    continuous_not_modelsCEnum⟩

end TypeStructure
end ContinuityAndUniformModulus
