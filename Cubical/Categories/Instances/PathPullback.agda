{-
  Pullbacks of functors along paths. A cone remembers its commuting
  path. Object types need neither sethood nor univalence.
-}
module Cubical.Categories.Instances.PathPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding
open import Cubical.Modalities.Family
open import Cubical.Categories.Category
open import Cubical.Categories.Functor.Base
open import Cubical.Categories.Functor.Properties
open import Cubical.Categories.Functor.Modal
open import Cubical.Categories.Instances.BinProduct
open import Cubical.Categories.Displayed.Instances.Path
open import Cubical.Categories.Displayed.Instances.Reindex.Base
open import Cubical.Categories.Instances.TotalCategory.Base

open ModalFamily

private
  variable
    ℓL ℓL' ℓM ℓM' ℓR ℓR' ℓX ℓX' : Level

private
  module Core
    {L : Category ℓL ℓL'} {M : Category ℓM ℓM'}
    {R : Category ℓR ℓR'}
    (F : Functor L M) (G : Functor R M) where
    open Category
    open Functor

    apex : Category (ℓ-max (ℓ-max ℓL ℓR) ℓM) (ℓ-max (ℓ-max ℓL' ℓR') ℓM')
    apex = ∫C (reindex (PathC M) (F ×F G))

    Obj : Type (ℓ-max (ℓ-max ℓL ℓR) ℓM)
    Obj = apex .ob

    π₁ : Functor apex L
    π₁ .F-ob x = x .fst .fst
    π₁ .F-hom f = f .fst .fst
    π₁ .F-id = refl
    π₁ .F-seq _ _ = refl

    π₂ : Functor apex R
    π₂ .F-ob x = x .fst .snd
    π₂ .F-hom f = f .fst .snd
    π₂ .F-id = refl
    π₂ .F-seq _ _ = refl

    commutes : F ∘F π₁ ≡ G ∘F π₂
    commutes = Functor≡ snd (λ p → p .snd)

    isPropHomPath : (x y : Obj) (fg : L [ x .fst .fst , y .fst .fst ]
                            × R [ x .fst .snd , y .fst .snd ]) →
      isProp (PathP (λ i → M [ x .snd i , y .snd i ])
        (F-hom F (fg .fst)) (F-hom G (fg .snd)))
    isPropHomPath x y (f , g) =
      hasPropHomsPathC M (F-hom F f , F-hom G g) (x .snd) (y .snd)

    module Universal (X : Category ℓX ℓX') where
      Cone : Type (ℓ-max (ℓ-max ℓX ℓX')
        (ℓ-max (ℓ-max ℓL ℓL') (ℓ-max (ℓ-max ℓR ℓR') (ℓ-max ℓM ℓM'))))
      Cone = Σ[ U ∈ Functor X L ] Σ[ V ∈ Functor X R ] F ∘F U ≡ G ∘F V

      -- Comparison.pair≡intro identifies this introduction rule with
      -- TC.intro, introS and PathReflection⁻. Their composite needs reindS'
      -- because (F ×F G) ∘F (U ,F V) and (F ∘F U) ,F (G ∘F V) agree on
      -- objects and morphisms but differ definitionally in their functor laws.
      -- Defining pair directly keeps conversion checks on its components cheap.
      pair : Cone → Functor X apex
      pair (U , V , p) .F-ob x = (F-ob U x , F-ob V x) , λ i → F-ob (p i) x
      pair (U , V , p) .F-hom f =
        (F-hom U f , F-hom V f) , λ i → F-hom (p i) f
      pair (U , V , p) .F-id =
        Σ≡Prop (isPropHomPath _ _) (λ i → F-id U i , F-id V i)
      pair (U , V , p) .F-seq f g =
        Σ≡Prop (isPropHomPath _ _) (λ i → F-seq U f g i , F-seq V f g i)

      cone : Functor X apex → Cone
      cone H = (π₁ ∘F H) , (π₂ ∘F H) ,
        Functor≡ (λ x → F-ob H x .snd) (λ f → F-hom H f .snd)

      pairCone : (H : Functor X apex) → pair (cone H) ≡ H
      pairCone H = Functor≡ (λ _ → refl) (λ _ → refl)

      -- The two projection equations alone would forget the path p.
      -- Fill the square in the functor type, including that third component.
      conePair : (c : Cone) → cone (pair c) ≡ c
      conePair c@(U , V , p) i = u i , v i ,
        FunctorSquare (cone (pair c) .snd .snd) p
          (cong (F ∘F_) u) (cong (G ∘F_) v) (λ _ j → F-ob (p j)) i
        where
        u : π₁ ∘F pair c ≡ U
        u = Functor≡ (λ _ → refl) (λ _ → refl)
        v : π₂ ∘F pair c ≡ V
        v = Functor≡ (λ _ → refl) (λ _ → refl)

      coneEquiv : Functor X apex ≃ Cone
      coneEquiv = isoToEquiv (iso cone pair conePair pairCone)

    fiber₁ : (x : L .ob) → fiber (G .F-ob) (F .F-ob x) → fiber (π₁ .F-ob) x
    fiber₁ x (y , p) = ((x , y) , sym p) , refl

    surjective₁ : (D : ModalFamily) → ◯SurjectiveOb D G → ◯SurjectiveOb D π₁
    surjective₁ D sur x = fmap D (fiber₁ x) (sur (F .F-ob x))

    embedding₁ : isEmbedding (G .F-ob) → isEmbedding (π₁ .F-ob)
    embedding₁ emb = isEmbedding-∘ proj (iso→isEmbedding reorder)
      where
      Fib = λ x → fiber (G .F-ob) (F .F-ob x)
      reorder : Iso Obj (Σ _ Fib)
      reorder = iso (λ { ((x , y) , p) → x , y , sym p })
                    (λ { (x , y , p) → (x , y) , sym p })
                    (λ _ → refl) (λ _ → refl)
      proj : isEmbedding (fst {B = Fib})
      proj _ _ = isEmbeddingFstΣProp
        (λ x → isEmbedding→hasPropFibers emb (F .F-ob x))

    module HomLifts (x y : Obj) where
      private
        PathHom : I → Type ℓM'
        PathHom = λ i → M [ x .snd i , y .snd i ]

      across₁ : L [ π₁ ⟅ x ⟆ , π₁ ⟅ y ⟆ ] →
        M [ G ⟅ π₂ ⟅ x ⟆ ⟆ , G ⟅ π₂ ⟅ y ⟆ ⟆ ]
      across₁ f = transport (λ i → PathHom i) (F-hom F f)

      lift₁ : ∀ f → fiber (F-hom G) (across₁ f) →
        fiber (F-hom π₁ {x} {y}) f
      lift₁ f (g , p) = ((f , g) , toPathP (sym p)) , refl

      faithful₁ : isFaithful G → ∀ (s t : apex [ x , y ]) →
        F-hom π₁ {x} {y} s ≡ F-hom π₁ {x} {y} t → s ≡ t
      faithful₁ faith ((f , g) , p) ((f' , g') , q) a =
        Σ≡Prop (isPropHomPath x y) (λ i → a i , b i)
        where
        b = faith _ _ g g' (sym (fromPathP p) ∙ cong across₁ a ∙ fromPathP q)

    full₁ : (D : ModalFamily) → ◯Full D G → ◯Full D π₁
    full₁ D h x y f =
      fmap D (HomLifts.lift₁ x y f) (h _ _ (HomLifts.across₁ x y f))

    faithful₁ : isFaithful G → isFaithful π₁
    faithful₁ h x y = HomLifts.faithful₁ x y h

    fullyFaithful₁ : isFullyFaithful G → isFullyFaithful π₁
    fullyFaithful₁ h = isFull+Faithful→isFullyFaithful {F = π₁}
      (full₁ propTruncFamily (isFullyFaithful→Full {F = G} h))
      (faithful₁ (isFullyFaithful→Faithful {F = G} h))

module PathPullback {L : Category ℓL ℓL'} {M : Category ℓM ℓM'}
                    {R : Category ℓR ℓR'} (F : Functor L M) (G : Functor R M)
                    where
  open Category
  open Functor

  open Core F G public hiding (module HomLifts)
  private
    module Q = Core G F

  -- Reverse the matching path on objects and its dependent path on morphisms.
  -- Swapping twice computes to the original data, including the witnesses.
  swap : Functor apex Q.apex
  swap = Q.Universal.pair apex (π₂ , π₁ , sym commutes)

  unswap : Functor Q.apex apex
  unswap = Universal.pair Q.apex (Q.π₂ , Q.π₁ , sym Q.commutes)

  swapInvolutive : unswap ∘F swap ≡ 𝟙⟨ apex ⟩
  swapInvolutive = Functor≡ (λ _ → refl) (λ _ → refl)

  module BySwap {X : Category ℓX ℓX'} (H : Functor Q.apex X) where
    onOb : ∀ z → fiber (H .F-ob) z → fiber ((H ∘F swap) .F-ob) z
    onOb z (x , p) = unswap ⟅ x ⟆ , p

    onHom : ∀ x y f →
      fiber (H .F-hom {swap ⟅ x ⟆} {swap ⟅ y ⟆}) f →
      fiber ((H ∘F swap) .F-hom {x} {y}) f
    onHom x y f (g , p) = unswap .F-hom g , p

    surjective : (D : ModalFamily) → ◯SurjectiveOb D H →
      ◯SurjectiveOb D (H ∘F swap)
    surjective D h z = fmap D (onOb z) (h z)

    embedding : isEmbedding (H .F-ob) → isEmbedding ((H ∘F swap) .F-ob)
    embedding h = isEmbedding-∘ h (iso→isEmbedding
      (iso (swap .F-ob) (unswap .F-ob) (λ _ → refl) (λ _ → refl)))

    full : (D : ModalFamily) → ◯Full D H → ◯Full D (H ∘F swap)
    full D h x y f = fmap D (onHom x y f) (h _ _ f)

    faithful : isFaithful H → isFaithful (H ∘F swap)
    faithful h x y f g p = cong (unswap .F-hom)
      (h _ _ (swap .F-hom f) (swap .F-hom g) p)

    fullyFaithful : isFullyFaithful H → isFullyFaithful (H ∘F swap)
    fullyFaithful = isFullyFaithfulG∘F {F = swap} {G = H}
      (λ x y → isoToEquiv (iso (swap .F-hom {x} {y}) (unswap .F-hom)
        (λ _ → refl) (λ _ → refl)) .snd)

  private
    module Rev = BySwap Q.π₁

  fiber₂ : (y : R .ob) → fiber (F .F-ob) (G .F-ob y) → fiber (π₂ .F-ob) y
  fiber₂ y h = Rev.onOb y (Q.fiber₁ y h)

  module HomLifts (x y : Obj) where
    open Core.HomLifts F G x y public
    private
      module H = Q.HomLifts (swap ⟅ x ⟆) (swap ⟅ y ⟆)

    across₂ : R [ π₂ ⟅ x ⟆ , π₂ ⟅ y ⟆ ] →
      M [ F ⟅ π₁ ⟅ x ⟆ ⟆ , F ⟅ π₁ ⟅ y ⟆ ⟆ ]
    across₂ = H.across₁

    lift₂ : ∀ g → fiber (F-hom F) (across₂ g) →
      fiber (F-hom π₂ {x} {y}) g
    lift₂ g h = Rev.onHom x y g (H.lift₁ g h)

    faithful₂ : isFaithful F → ∀ (s t : apex [ x , y ]) →
      F-hom π₂ {x} {y} s ≡ F-hom π₂ {x} {y} t → s ≡ t
    faithful₂ h = Rev.faithful (Q.faithful₁ h) x y

  surjective₂ : (D : ModalFamily) → ◯SurjectiveOb D F → ◯SurjectiveOb D π₂
  surjective₂ D h = Rev.surjective D (Q.surjective₁ D h)

  embedding₂ : isEmbedding (F .F-ob) → isEmbedding (π₂ .F-ob)
  embedding₂ h = Rev.embedding (Q.embedding₁ h)

  full₂ : (D : ModalFamily) → ◯Full D F → ◯Full D π₂
  full₂ D h = Rev.full D (Q.full₁ D h)

  faithful₂ : isFaithful F → isFaithful π₂
  faithful₂ h = Rev.faithful (Q.faithful₁ h)

  fullyFaithful₂ : isFullyFaithful F → isFullyFaithful π₂
  fullyFaithful₂ h = Rev.fullyFaithful (Q.fullyFaithful₁ h)
