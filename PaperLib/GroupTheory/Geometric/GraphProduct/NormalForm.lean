module

public import PaperLib.GroupTheory.Geometric.GraphProduct.Basic

/-!
# Green's Normal Form Theorem for Graph Products of Groups

Using the van der Waerden action of `GraphProduct Γ G` on shuffle-equivalence classes of reduced
syllable words `ReducedQuotient Γ G`, this module proves Green's normal form theorem: two reduced
syllable words evaluate to the same element if and only if they are shuffle-equivalent. From the
resulting canonical bijection `reducedQuotientEquiv`, it defines well-defined `syllableLength` and
finite vertex `support`, and deduces injectivity of the canonical vertex homomorphisms `of Γ G v`.

## Main declarations
- `SimpleGraph.GraphProduct.ReducedWord`, `SimpleGraph.GraphProduct.instSetoidReducedWord`,
  `SimpleGraph.GraphProduct.ReducedQuotient`
- `SimpleGraph.GraphProduct.evalWord_eq_evalWord_iff`,
  `SimpleGraph.GraphProduct.evalWord_eq_one_iff`,
  `SimpleGraph.GraphProduct.reducedQuotientEquiv`
- `SimpleGraph.GraphProduct.wordSupport`, `SimpleGraph.GraphProduct.syllableLength`,
  `SimpleGraph.GraphProduct.support`, `SimpleGraph.GraphProduct.of_injective`,
  `SimpleGraph.GraphProduct.nontrivial_of_nontrivial`
-/

public section

namespace SimpleGraph

namespace GraphProduct

section GreenNormalForm

variable {V : Type*}

/-- The subtype of reduced syllable words over `Γ` and `G`. -/
abbrev ReducedWord (Γ : SimpleGraph V) (G : V → Type*) [∀ v, One (G v)] : Type _ :=
  {W : List (Syllable G) // IsReducedWord Γ W}

/-- Setoid on `ReducedWord Γ G` induced by shuffle equivalence `ShuffleEquiv Γ`. -/
instance instSetoidReducedWord (Γ : SimpleGraph V) (G : V → Type*) [∀ v, One (G v)] :
    Setoid (ReducedWord Γ G) where
  r W₁ W₂ := ShuffleEquiv Γ W₁.val W₂.val
  iseqv := ⟨fun W ↦ .refl W.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Quotient `R / ≡_sh` of reduced words modulo shuffle equivalence. -/
abbrev ReducedQuotient (Γ : SimpleGraph V) (G : V → Type*) [∀ v, One (G v)] : Type _ :=
  Quotient (instSetoidReducedWord Γ G)

section VanDerWaerden

variable {Γ : SimpleGraph V} {G : V → Type*} [∀ v, Group (G v)]

private def NoHeadWord (Γ : SimpleGraph V) (v : V) (W : List (Syllable G)) : Prop :=
  ¬ ∃ (s : Syllable G) (Z : List (Syllable G)), s.1 = v ∧ ShuffleEquiv Γ W (s :: Z)

private lemma noHeadWord_iff_of_shuffleEquiv {v : V} {W₁ W₂ : List (Syllable G)}
    (h : ShuffleEquiv Γ W₁ W₂) : NoHeadWord Γ v W₁ ↔ NoHeadWord Γ v W₂ :=
  not_congr ⟨fun ⟨s, Z, hv, h₁⟩ ↦ ⟨s, Z, hv, h.symm.trans h₁⟩,
    fun ⟨s, Z, hv, h₂⟩ ↦ ⟨s, Z, hv, h.trans h₂⟩⟩

private def NoHead (Γ : SimpleGraph V) (v : V) : ReducedQuotient Γ G → Prop :=
  Quotient.lift (fun W : ReducedWord Γ G ↦ NoHeadWord Γ v W.val)
    fun _ _ h ↦ propext (noHeadWord_iff_of_shuffleEquiv h)

private def consReduced {v : V} {x : G v} (hx : x ≠ 1) (Z : ReducedWord Γ G)
    (hZ : NoHead Γ v ⟦Z⟧) : ReducedWord Γ G :=
  ⟨⟨v, ⟨x, hx⟩⟩ :: Z.val, isReducedWord_cons_iff_not_exists_shuffleEquiv.mpr ⟨Z.property, hZ⟩⟩

private noncomputable def psiFun (v : V) (x : G v)
    (z : {ω : ReducedQuotient Γ G // NoHead Γ v ω}) : ReducedQuotient Γ G := by
  classical
  exact if hx : x = 1 then z.val
    else Quotient.hrecOn z.val (motive := fun ω ↦ NoHead Γ v ω → ReducedQuotient Γ G)
      (fun Z hZ ↦ ⟦consReduced hx Z hZ⟧)
      (fun _ _ h ↦ Function.hfunext (propext (noHeadWord_iff_of_shuffleEquiv h))
        fun _ _ _ ↦ heq_of_eq (Quotient.sound (h.cons ⟨v, ⟨x, hx⟩⟩))) z.property

private lemma psiFun_one (v : V) (z : {ω : ReducedQuotient Γ G // NoHead Γ v ω}) :
    psiFun v 1 z = z.val := by
  simp [psiFun]

private lemma psiFun_ne_one {v : V} {x : G v} (hx : x ≠ 1) (Z : ReducedWord Γ G)
    (hZ : NoHead Γ v ⟦Z⟧) : psiFun v x ⟨⟦Z⟧, hZ⟩ = ⟦consReduced hx Z hZ⟧ := by
  simp only [psiFun, hx, ↓reduceDIte]; rfl

private lemma noHead_psiFun_iff (v : V) (x : G v)
    (z : {ω : ReducedQuotient Γ G // NoHead Γ v ω}) :
    NoHead Γ v (psiFun v x z) ↔ x = 1 := by
  classical
  if hx : x = 1 then subst hx; simpa [psiFun_one] using z.property
  else
    refine ⟨fun hno ↦ False.elim ?_, fun h ↦ (hx h).elim⟩
    rcases z with ⟨ω, hω⟩
    refine Quotient.inductionOn ω (fun Z hZ hno ↦ ?_) hω hno
    rw [psiFun_ne_one hx Z hZ] at hno
    exact hno ⟨⟨v, ⟨x, hx⟩⟩, Z.val, rfl, .refl _⟩

private lemma psiFun_bijective (v : V) :
    Function.Bijective
      (fun p : G v × {ω : ReducedQuotient Γ G // NoHead Γ v ω} ↦ psiFun v p.1 p.2) := by
  classical
  refine ⟨?_, fun ω ↦ ?_⟩
  · rintro ⟨x₁, z₁, hz₁⟩ ⟨x₂, z₂, hz₂⟩ heq; dsimp only at heq
    have hx_iff : x₁ = 1 ↔ x₂ = 1 := by
      rw [← noHead_psiFun_iff v x₁ ⟨z₁, hz₁⟩, heq, noHead_psiFun_iff v x₂ ⟨z₂, hz₂⟩]
    if hx₁ : x₁ = 1 then
      have hx₂ : x₂ = 1 := hx_iff.mp hx₁
      subst hx₁; subst hx₂; simp only [psiFun_one] at heq; subst heq; rfl
    else
      have hx₂ : x₂ ≠ 1 := fun h ↦ hx₁ (hx_iff.mpr h)
      refine Quotient.inductionOn₂ z₁ z₂ (fun Z₁ Z₂ hz₁ hz₂ heq ↦ ?_) hz₁ hz₂ heq
      rw [psiFun_ne_one hx₁ Z₁ hz₁, psiFun_ne_one hx₂ Z₂ hz₂] at heq
      obtain ⟨hs_eq, hZ_sh⟩ := shuffleEquiv_cons_cons_of_fst_eq (s := ⟨v, ⟨x₁, hx₁⟩⟩) (s' := ⟨v,
        ⟨x₂, hx₂⟩⟩) rfl (Quotient.exact heq)
      have hx_eq : x₁ = x₂ := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hs_eq).2)
      subst hx_eq; exact Prod.ext rfl (Subtype.ext (Quotient.sound hZ_sh))
  · if hω : NoHead Γ v ω then exact ⟨(1, ⟨ω, hω⟩), psiFun_one v ⟨ω, hω⟩⟩
    else
      refine Quotient.inductionOn ω (fun W hnot ↦ ?_) hω
      change ¬ NoHeadWord Γ v W.val at hnot; dsimp only [NoHeadWord] at hnot; push Not at hnot
      obtain ⟨⟨v', x, hx⟩, Z, hv', hsh⟩ := hnot; dsimp only at hv'; cases hv'
      obtain ⟨hZ_red, hZ_no⟩ := isReducedWord_cons_iff_not_exists_shuffleEquiv.mp
        ((hsh.isReducedWord_iff).mp W.property)
      exact ⟨(x, ⟨⟦⟨Z, hZ_red⟩⟧, hZ_no⟩), (psiFun_ne_one hx ⟨Z, hZ_red⟩ hZ_no).trans (Quotient.sound
        hsh.symm)⟩

private noncomputable def psiEquiv (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    G v × {ω : ReducedQuotient Γ G // NoHead Γ v ω} ≃ ReducedQuotient Γ G :=
  Equiv.ofBijective (fun p ↦ psiFun v p.1 p.2) (psiFun_bijective v)

private noncomputable def stepHom (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    G v →* Equiv.Perm (ReducedQuotient Γ G) where
  toFun g := (psiEquiv Γ G v).symm.trans
    ((Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _)).trans (psiEquiv Γ G v))
  map_one' := by ext ω; obtain ⟨⟨x, z⟩, rfl⟩ := (psiEquiv Γ G v).surjective ω; simp
  map_mul' _ _ := by
    ext ω; obtain ⟨⟨x, z⟩, rfl⟩ := (psiEquiv Γ G v).surjective ω
    simp [Equiv.Perm.mul_apply, mul_assoc]

private lemma stepHom_psiFun (v : V) (g x : G v) (z : {ω : ReducedQuotient Γ G // NoHead Γ v ω}) :
    stepHom Γ G v g (psiFun v x z) = psiFun v (g * x) z := by
  change (psiEquiv Γ G v) ((g * ((psiEquiv Γ G v).symm (psiEquiv Γ G v (x, z))).1),
    ((psiEquiv Γ G v).symm (psiEquiv Γ G v (x, z))).2) = psiFun v (g * x) z
  rw [(psiEquiv Γ G v).symm_apply_apply]; rfl

private lemma noHead_psiFun_of_adj {u v : V} (hadj : Γ.Adj u v) (x : G u) {z : ReducedQuotient Γ G}
    (hu : NoHead Γ u z) (hv : NoHead Γ v z) : NoHead Γ v (psiFun u x ⟨z, hu⟩) := by
  classical
  if hx : x = 1 then subst hx; simpa [psiFun_one] using hv
  else
    refine Quotient.inductionOn z (fun Z hu hv ↦ ?_) hu hv
    rw [psiFun_ne_one hx Z hu]; rintro ⟨t, W', htv, hsh⟩
    obtain ⟨_ | ⟨_, pre⟩, suf, heq, _, hsh'⟩ := shuffleEquiv_cons_iff.mp hsh
    · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hadj.ne htv
    · obtain ⟨rfl, _⟩ := List.cons.inj heq; exact hv ⟨t, pre ++ suf, htv, hsh'⟩

private lemma psiFun_psiFun_comm_of_adj {u v : V} (hadj : Γ.Adj u v) (x : G u) (y : G v)
    {z : ReducedQuotient Γ G} (hu : NoHead Γ u z) (hv : NoHead Γ v z) :
    psiFun u x ⟨psiFun v y ⟨z, hv⟩, noHead_psiFun_of_adj hadj.symm y hv hu⟩ =
      psiFun v y ⟨psiFun u x ⟨z, hu⟩, noHead_psiFun_of_adj hadj x hu hv⟩ := by
  classical
  if hx : x = 1 then subst hx; simp [psiFun_one]
  else if hy : y = 1 then subst hy; simp [psiFun_one]
  else
    refine Quotient.inductionOn z (fun Z hu hv ↦ ?_) hu hv
    have hvu' : NoHead Γ u ⟦consReduced hy Z hv⟧ := psiFun_ne_one hy Z hv ▸ noHead_psiFun_of_adj
      hadj.symm y hv hu
    have huv' : NoHead Γ v ⟦consReduced hx Z hu⟧ := psiFun_ne_one hx Z hu ▸ noHead_psiFun_of_adj
      hadj x hu hv
    rw [show (⟨psiFun v y ⟨⟦Z⟧, hv⟩, _⟩ : {ω // NoHead Γ u ω}) = ⟨⟦consReduced hy Z hv⟧, hvu'⟩ from
      Subtype.ext (psiFun_ne_one hy Z hv), show (⟨psiFun u x ⟨⟦Z⟧, hu⟩, _⟩ : {ω // NoHead Γ v ω}) =
      ⟨⟦consReduced hx Z hu⟧, huv'⟩ from Subtype.ext (psiFun_ne_one hx Z hu), psiFun_ne_one hx _
      hvu', psiFun_ne_one hy _ huv']
    exact Quotient.sound (.of_step (.swap [] Z.val ⟨u, ⟨x, hx⟩⟩ ⟨v, ⟨y, hy⟩⟩ hadj))

private lemma exists_double_psiFun_of_adj {u v : V} (hadj : Γ.Adj u v) (ω : ReducedQuotient Γ G) :
    ∃ (x : G u) (y : G v) (z : ReducedQuotient Γ G) (hu : NoHead Γ u z) (hv : NoHead Γ v z),
      ω = psiFun u x ⟨psiFun v y ⟨z, hv⟩, noHead_psiFun_of_adj hadj.symm y hv hu⟩ := by
  classical
  obtain ⟨⟨x, ω₁, hu₁⟩, rfl⟩ := (psiEquiv Γ G u).surjective ω
  obtain ⟨⟨y, z, hv⟩, hω₁⟩ := (psiEquiv Γ G v).surjective ω₁
  change psiFun v y ⟨z, hv⟩ = ω₁ at hω₁; subst hω₁; refine ⟨x, y, z, ?_, hv, rfl⟩
  if hy : y = 1 then subst hy; simpa [psiFun_one] using hu₁
  else
    refine Quotient.inductionOn z (fun Z hv hu₁ ↦ ?_) hv hu₁
    rintro ⟨t, Z', htu, hsh⟩; rw [psiFun_ne_one hy Z hv] at hu₁
    exact hu₁ ⟨t, ⟨v, ⟨y, hy⟩⟩ :: Z', htu, (hsh.cons ⟨v, ⟨y, hy⟩⟩).trans (.of_step (.swap [] Z' ⟨v,
      ⟨y, hy⟩⟩ t (htu ▸ hadj.symm)))⟩

private lemma commute_stepHom_of_adj {u v : V} (hadj : Γ.Adj u v) (g : G u) (k : G v) :
    Commute (stepHom Γ G v k) (stepHom Γ G u g) := by
  rw [commute_iff_eq]; ext ω; obtain ⟨x, y, z, hu, hv, rfl⟩ := exists_double_psiFun_of_adj hadj ω
  simp only [Equiv.Perm.mul_apply]
  rw [stepHom_psiFun u g x, psiFun_psiFun_comm_of_adj hadj (g * x) y hu hv, stepHom_psiFun v k y,
    psiFun_psiFun_comm_of_adj hadj x y hu hv, stepHom_psiFun v k y, ← psiFun_psiFun_comm_of_adj hadj
    x (k * y) hu hv, stepHom_psiFun u g x, psiFun_psiFun_comm_of_adj hadj (g * x) (k * y) hu hv]

private noncomputable def actionHom (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] :
    GraphProduct Γ G →* Equiv.Perm (ReducedQuotient Γ G) :=
  lift (stepHom Γ G) fun _ _ hadj g k ↦ (commute_stepHom_of_adj hadj g k).symm

private lemma actionHom_evalWord_nil_class {W : List (Syllable G)} (hW : IsReducedWord Γ W) :
    actionHom Γ G (evalWord Γ W) ⟦⟨[], isReducedWord_nil Γ⟩⟧ = ⟦⟨W, hW⟩⟧ := by
  induction W with
  | nil => simp
  | cons s U ih =>
    obtain ⟨v, x, hx⟩ := s
    obtain ⟨hU, hno⟩ := isReducedWord_cons_iff_not_exists_shuffleEquiv.mp hW
    simp only [evalWord_cons, map_mul, Equiv.Perm.mul_apply, ih hU]
    have hact : actionHom Γ G (of Γ G v x) = stepHom Γ G v x := lift_of _ _ v x
    rw [hact]
    let zU : {ω : ReducedQuotient Γ G // NoHead Γ v ω} := ⟨⟦⟨U, hU⟩⟧, hno⟩
    have h1 : (⟦⟨U, hU⟩⟧ : ReducedQuotient Γ G) = psiFun v 1 zU := (psiFun_one v zU).symm
    rw [h1, stepHom_psiFun, mul_one, psiFun_ne_one hx ⟨U, hU⟩ hno]; rfl

/-- **Green's Normal Form Theorem**: two reduced syllable words evaluate to the same element in
`GraphProduct Γ G` if and only if they are shuffle-equivalent. -/
theorem evalWord_eq_evalWord_iff {W₁ W₂ : List (Syllable G)} (h₁ : IsReducedWord Γ W₁)
    (h₂ : IsReducedWord Γ W₂) : evalWord Γ W₁ = evalWord Γ W₂ ↔ ShuffleEquiv Γ W₁ W₂ := by
  refine ⟨fun heq ↦ ?_, ShuffleEquiv.evalWord_eq⟩
  have hact := congrArg (fun g ↦ actionHom Γ G g ⟦⟨[], isReducedWord_nil Γ⟩⟧) heq
  rw [actionHom_evalWord_nil_class h₁, actionHom_evalWord_nil_class h₂] at hact
  exact Quotient.exact hact

/-- A reduced syllable word evaluates to `1` in `GraphProduct Γ G` if and only if it is empty. -/
theorem evalWord_eq_one_iff {W : List (Syllable G)} (hW : IsReducedWord Γ W) :
    evalWord Γ W = 1 ↔ W = [] := by
  rw [← evalWord_nil Γ, evalWord_eq_evalWord_iff hW (isReducedWord_nil Γ)]
  exact ⟨fun h ↦ shuffleEquiv_nil_iff.mp h.symm, by rintro rfl; exact .refl []⟩

/-- Canonical bijection `R / ≡_sh ≃ GraphProduct Γ G` induced by syllable-word evaluation. -/
noncomputable def reducedQuotientEquiv (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] :
    ReducedQuotient Γ G ≃ GraphProduct Γ G where
  toFun := Quotient.lift (fun W : ReducedWord Γ G ↦ evalWord Γ W.val) fun _ _ h ↦ h.evalWord_eq
  invFun g := actionHom Γ G g ⟦⟨[], isReducedWord_nil Γ⟩⟧
  left_inv := Quotient.ind fun W ↦ actionHom_evalWord_nil_class W.property
  right_inv g := by
    obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
    exact congrArg _ (actionHom_evalWord_nil_class hW)

/-- Evaluating a reduced-word quotient representative agrees with `evalWord`. -/
@[simp, grind =] theorem reducedQuotientEquiv_mk (W : ReducedWord Γ G) :
    reducedQuotientEquiv Γ G ⟦W⟧ = evalWord Γ W.val := (rfl)

/-- Applying `(reducedQuotientEquiv Γ G).symm` to an evaluated reduced word recovers its class. -/
@[simp, grind =] theorem reducedQuotientEquiv_symm_evalWord {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) : (reducedQuotientEquiv Γ G).symm (evalWord Γ W) = ⟦⟨W, hW⟩⟧ :=
  (reducedQuotientEquiv Γ G).symm_apply_apply ⟦⟨W, hW⟩⟧

/-- `(reducedQuotientEquiv Γ G).symm` sends `1` to the class of the empty reduced word. -/
@[simp] theorem reducedQuotientEquiv_symm_one :
    (reducedQuotientEquiv Γ G).symm 1 = ⟦⟨[], isReducedWord_nil Γ⟩⟧ := by
  simpa using reducedQuotientEquiv_symm_evalWord (G := G) (isReducedWord_nil Γ)

end VanDerWaerden

section LengthAndSupport

variable {Γ : SimpleGraph V} {G : V → Type*}

/-- The finite set of vertices occurring in a syllable word `W`. -/
noncomputable def wordSupport [∀ v, One (G v)] (W : List (Syllable G)) : Finset V := by
  classical exact (W.map Sigma.fst).toFinset

/-- Membership characterization of `wordSupport W`. -/
@[simp, grind =] theorem mem_wordSupport_iff [∀ v, One (G v)] {v : V} {W : List (Syllable G)} :
    v ∈ wordSupport W ↔ ∃ s ∈ W, s.1 = v := by
  classical simp [wordSupport]

/-- The vertex support of the empty syllable word is `∅`. -/
@[simp, grind =] theorem wordSupport_nil [∀ v, One (G v)] :
    wordSupport ([] : List (Syllable G)) = ∅ := by
  ext v; simp

/-- The vertex support of a single-syllable word `[s]` is `{s.1}`. -/
@[simp, grind =] theorem wordSupport_singleton [∀ v, One (G v)] (s : Syllable G) :
    wordSupport [s] = {s.1} := by
  ext v; simp [eq_comm]

/-- Shuffle-equivalent syllable words have the same vertex support. -/
theorem ShuffleEquiv.wordSupport_eq [∀ v, One (G v)] {W₁ W₂ : List (Syllable G)}
    (h : ShuffleEquiv Γ W₁ W₂) : wordSupport W₁ = wordSupport W₂ := by
  ext v; simp only [mem_wordSupport_iff]
  exact ⟨fun ⟨s, hs, hv⟩ ↦ ⟨s, h.perm.mem_iff.mp hs, hv⟩,
    fun ⟨s, hs, hv⟩ ↦ ⟨s, h.perm.mem_iff.mpr hs, hv⟩⟩

section Group

variable [∀ v, Group (G v)]

/-- Well-defined syllable length `ℓ_syl(g)` of `g : GraphProduct Γ G`. -/
noncomputable def syllableLength (g : GraphProduct Γ G) : ℕ :=
  Quotient.lift (fun W : ReducedWord Γ G ↦ W.val.length)
    (fun _ _ h ↦ ShuffleEquiv.length_eq h) ((reducedQuotientEquiv Γ G).symm g)

/-- Definitional formula for `syllableLength g`. -/
theorem syllableLength_def (g : GraphProduct Γ G) :
    syllableLength g = Quotient.lift (fun W ↦ W.val.length) (fun _ _ ↦ ShuffleEquiv.length_eq)
      ((reducedQuotientEquiv Γ G).symm g) := (rfl)

/-- The syllable length of the evaluation of a reduced word `W` equals `W.length`. -/
@[simp, grind =] theorem syllableLength_evalWord_of_isReducedWord {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) : syllableLength (evalWord Γ W) = W.length := by
  simp [syllableLength_def, reducedQuotientEquiv_symm_evalWord hW]

/-- Every syllable word `W` evaluates to an element of syllable length at most `W.length`. -/
theorem syllableLength_evalWord_le (W : List (Syllable G)) :
    syllableLength (evalWord Γ W) ≤ W.length := by
  obtain ⟨W', hW', hlen, heval⟩ := exists_isReducedWord_le_length_evalWord_eq (Γ := Γ) W
  rwa [← heval, syllableLength_evalWord_of_isReducedWord hW']

/-- The identity element `1 : GraphProduct Γ G` has syllable length `0`. -/
@[simp, grind =] theorem syllableLength_one : syllableLength (1 : GraphProduct Γ G) = 0 := by
  simpa using syllableLength_evalWord_of_isReducedWord (isReducedWord_nil Γ (G := G))

/-- An element of `GraphProduct Γ G` has syllable length `0` if and only if it equals `1`. -/
@[simp, grind =] theorem syllableLength_eq_zero_iff {g : GraphProduct Γ G} :
    syllableLength g = 0 ↔ g = 1 := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [syllableLength_evalWord_of_isReducedWord hW, List.length_eq_zero_iff, evalWord_eq_one_iff hW]

/-- Every nontrivial vertex element `of Γ G v x` (`x ≠ 1`) has syllable length `1`. -/
@[simp, grind =] theorem syllableLength_of_ne_one {v : V} {x : G v} (hx : x ≠ 1) :
    syllableLength (of Γ G v x) = 1 := by
  simpa using syllableLength_evalWord_of_isReducedWord
    (isReducedWord_singleton Γ (⟨v, ⟨x, hx⟩⟩ : Syllable G))

/-- Well-defined finite vertex support `supp(g) : Finset V` of `g : GraphProduct Γ G`. -/
noncomputable def support (g : GraphProduct Γ G) : Finset V :=
  Quotient.lift (fun W : ReducedWord Γ G ↦ wordSupport W.val)
    (fun _ _ h ↦ ShuffleEquiv.wordSupport_eq h) ((reducedQuotientEquiv Γ G).symm g)

/-- Definitional formula for `support g`. -/
theorem support_def (g : GraphProduct Γ G) :
    support g = Quotient.lift (fun W ↦ wordSupport W.val) (fun _ _ ↦ ShuffleEquiv.wordSupport_eq)
      ((reducedQuotientEquiv Γ G).symm g) := (rfl)

/-- The vertex support of the evaluation of a reduced word `W` equals `wordSupport W`. -/
@[simp, grind =] theorem support_evalWord_of_isReducedWord {W : List (Syllable G)}
    (hW : IsReducedWord Γ W) : support (evalWord Γ W) = wordSupport W := by
  simp [support_def, reducedQuotientEquiv_symm_evalWord hW]

/-- The identity element `1 : GraphProduct Γ G` has empty vertex support. -/
@[simp, grind =] theorem support_one : support (1 : GraphProduct Γ G) = ∅ := by
  simpa using support_evalWord_of_isReducedWord (isReducedWord_nil Γ (G := G))

/-- An element of `GraphProduct Γ G` has empty vertex support if and only if it equals `1`. -/
@[simp, grind =] theorem support_eq_empty_iff {g : GraphProduct Γ G} : support g = ∅ ↔ g = 1 := by
  obtain ⟨W, hW, rfl⟩ := exists_isReducedWord_evalWord_eq (Γ := Γ) g
  rw [support_evalWord_of_isReducedWord hW, evalWord_eq_one_iff hW]
  refine ⟨fun hemp ↦ ?_, fun h ↦ h ▸ wordSupport_nil⟩
  rcases W with _ | ⟨s, W'⟩; · rfl
  have hmem : s.1 ∈ wordSupport (s :: W') := mem_wordSupport_iff.mpr ⟨s, List.mem_cons_self, rfl⟩
  rw [hemp] at hmem; exact (Finset.notMem_empty _ hmem).elim

/-- Every nontrivial vertex element `of Γ G v x` (`x ≠ 1`) has vertex support `{v}`. -/
@[simp, grind =] theorem support_of_ne_one {v : V} {x : G v} (hx : x ≠ 1) :
    support (of Γ G v x) = {v} := by
  simpa using support_evalWord_of_isReducedWord
    (isReducedWord_singleton Γ (⟨v, ⟨x, hx⟩⟩ : Syllable G))

/-- Every canonical vertex homomorphism `of Γ G v : G v →* GraphProduct Γ G` is injective. -/
theorem of_injective (Γ : SimpleGraph V) (G : V → Type*) [∀ v, Group (G v)] (v : V) :
    Function.Injective (of Γ G v) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx; rw [MonoidHom.mem_ker] at hx; by_contra hne
  have hlen := syllableLength_of_ne_one (Γ := Γ) hne
  rw [hx, syllableLength_one] at hlen; exact one_ne_zero hlen.symm

/-- Injectivity equivalence for the canonical vertex homomorphism `of Γ G v`. -/
@[simp, grind =] theorem of_inj {v : V} {x y : G v} : of Γ G v x = of Γ G v y ↔ x = y :=
  (of_injective Γ G v).eq_iff

/-- Kernel characterization for the canonical vertex homomorphism `of Γ G v`. -/
@[simp, grind =] theorem of_eq_one_iff {v : V} {x : G v} : of Γ G v x = 1 ↔ x = 1 := by
  simpa using of_inj (Γ := Γ) (G := G) (v := v) (x := x) (y := 1)

/-- If at least one vertex group `G v` is nontrivial, then `GraphProduct Γ G` is nontrivial. -/
theorem nontrivial_of_nontrivial (v : V) [Nontrivial (G v)] : Nontrivial (GraphProduct Γ G) :=
  (of_injective Γ G v).nontrivial

end Group

end LengthAndSupport

end GreenNormalForm

end GraphProduct

end SimpleGraph
