{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Primitive
import qualified MAlonzo.Code.Algebra.Bundles
import qualified MAlonzo.Code.Algebra.Structures
import qualified MAlonzo.Code.Relation.Binary.Reasoning.Base.Single
import qualified MAlonzo.Code.Relation.Binary.Reasoning.Syntax
import qualified MAlonzo.Code.Relation.Binary.Structures

-- Once.LinCore.VCode.Arm.Monoid.ForwardFold.rfold
d_rfold_76 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_Monoid_914 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
d_rfold_76 ~v0 ~v1 v2 v3 v4 = du_rfold_76 v2 v3 v4
du_rfold_76 ::
  MAlonzo.Code.Algebra.Bundles.T_Monoid_914 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
du_rfold_76 v0 v1 v2
  = case coe v2 of
      [] -> coe v1
      (:) v3 v4
        -> coe
             MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v3
             (coe du_rfold_76 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.ForwardFold.lfold
d_lfold_86 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_Monoid_914 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
d_lfold_86 ~v0 ~v1 v2 v3 v4 = du_lfold_86 v2 v3 v4
du_lfold_86 ::
  MAlonzo.Code.Algebra.Bundles.T_Monoid_914 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
du_lfold_86 v0 v1 v2
  = case coe v2 of
      [] -> coe v1
      (:) v3 v4
        -> coe
             du_lfold_86 (coe v0)
             (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1 v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.ForwardFold.lfold-rfold
d_lfold'45'rfold_142 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_Monoid_914 ->
  AgdaAny -> AgdaAny -> [AgdaAny] -> AgdaAny
d_lfold'45'rfold_142 ~v0 ~v1 v2 v3 v4 v5
  = du_lfold'45'rfold_142 v2 v3 v4 v5
du_lfold'45'rfold_142 ::
  MAlonzo.Code.Algebra.Bundles.T_Monoid_914 ->
  AgdaAny -> AgdaAny -> [AgdaAny] -> AgdaAny
du_lfold'45'rfold_142 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Relation.Binary.Structures.d_refl_36
             (MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                (coe
                   MAlonzo.Code.Algebra.Structures.d_isMagma_496
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                      (coe MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0)))))
             (coe
                MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
                (coe du_lfold_86 (coe v0) (coe v1) (coe v3)) v2)
      (:) v4 v5
        -> coe
             MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_begin__46
             (\ v6 v7 v8 ->
                coe
                  MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_start_36 v8)
             (coe
                MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
                (coe
                   du_lfold_86 (coe v0)
                   (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1 v4)
                   (coe v5))
                v2)
             (coe
                MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1
                (coe
                   MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v4
                   (coe du_rfold_76 (coe v0) (coe v2) (coe v5))))
             (coe
                MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8776''45''10217'_370
                (coe
                   MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_'8764''45'go_40
                   (coe
                      MAlonzo.Code.Relation.Binary.Structures.d_trans_40
                      (coe
                         MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                         (coe
                            MAlonzo.Code.Algebra.Structures.d_isMagma_496
                            (coe
                               MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                               (coe MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0)))))))
                (coe
                   MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
                   (coe
                      du_lfold_86 (coe v0)
                      (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1 v4)
                      (coe v5))
                   v2)
                (coe
                   MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
                   (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1 v4)
                   (coe du_rfold_76 (coe v0) (coe v2) (coe v5)))
                (coe
                   MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1
                   (coe
                      MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v4
                      (coe du_rfold_76 (coe v0) (coe v2) (coe v5))))
                (coe
                   MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8776''45''10217'_370
                   (coe
                      MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_'8764''45'go_40
                      (coe
                         MAlonzo.Code.Relation.Binary.Structures.d_trans_40
                         (coe
                            MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                            (coe
                               MAlonzo.Code.Algebra.Structures.d_isMagma_496
                               (coe
                                  MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                                  (coe MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0)))))))
                   (coe
                      MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
                      (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1 v4)
                      (coe du_rfold_76 (coe v0) (coe v2) (coe v5)))
                   (coe
                      MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1
                      (coe
                         MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v4
                         (coe du_rfold_76 (coe v0) (coe v2) (coe v5))))
                   (coe
                      MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1
                      (coe
                         MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v4
                         (coe du_rfold_76 (coe v0) (coe v2) (coe v5))))
                   (coe
                      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du__'8718'_494
                      (coe
                         MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_stop_54
                         (coe
                            MAlonzo.Code.Relation.Binary.Structures.d_refl_36
                            (coe
                               MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                               (coe
                                  MAlonzo.Code.Algebra.Structures.d_isMagma_496
                                  (coe
                                     MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                                     (coe MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0)))))))
                      (coe
                         MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1
                         (coe
                            MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v4
                            (coe du_rfold_76 (coe v0) (coe v2) (coe v5)))))
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_assoc_498
                      (MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                         (coe MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0)))
                      v1 v4 (coe du_rfold_76 (coe v0) (coe v2) (coe v5))))
                (coe
                   du_lfold'45'rfold_142 (coe v0)
                   (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0 v1 v4) (coe v2)
                   (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.ForwardFold.reassoc
d_reassoc_160 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_Monoid_914 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
d_reassoc_160 ~v0 ~v1 v2 v3 v4 = du_reassoc_160 v2 v3 v4
du_reassoc_160 ::
  MAlonzo.Code.Algebra.Bundles.T_Monoid_914 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
du_reassoc_160 v0 v1 v2
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_begin__46
      (\ v3 v4 v5 ->
         coe
           MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_start_36 v5)
      (coe
         MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
         (coe
            du_lfold_86 (coe v0)
            (coe MAlonzo.Code.Algebra.Bundles.d_ε_936 (coe v0)) (coe v2))
         v1)
      (coe du_rfold_76 (coe v0) (coe v1) (coe v2))
      (coe
         MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8776''45''10217'_370
         (coe
            MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_'8764''45'go_40
            (coe
               MAlonzo.Code.Relation.Binary.Structures.d_trans_40
               (coe
                  MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                  (coe
                     MAlonzo.Code.Algebra.Structures.d_isMagma_496
                     (coe
                        MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                        (coe MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0)))))))
         (coe
            MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
            (coe
               du_lfold_86 (coe v0)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_936 (coe v0)) (coe v2))
            v1)
         (coe
            MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
            (MAlonzo.Code.Algebra.Bundles.d_ε_936 (coe v0))
            (coe du_rfold_76 (coe v0) (coe v1) (coe v2)))
         (coe du_rfold_76 (coe v0) (coe v1) (coe v2))
         (coe
            MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8776''45''10217'_370
            (coe
               MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_'8764''45'go_40
               (coe
                  MAlonzo.Code.Relation.Binary.Structures.d_trans_40
                  (coe
                     MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                     (coe
                        MAlonzo.Code.Algebra.Structures.d_isMagma_496
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                           (coe MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0)))))))
            (coe
               MAlonzo.Code.Algebra.Bundles.d__'8729'__934 v0
               (MAlonzo.Code.Algebra.Bundles.d_ε_936 (coe v0))
               (coe du_rfold_76 (coe v0) (coe v1) (coe v2)))
            (coe du_rfold_76 (coe v0) (coe v1) (coe v2))
            (coe du_rfold_76 (coe v0) (coe v1) (coe v2))
            (coe
               MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du__'8718'_494
               (coe
                  MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_stop_54
                  (coe
                     MAlonzo.Code.Relation.Binary.Structures.d_refl_36
                     (coe
                        MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isMagma_496
                           (coe
                              MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                              (coe MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0)))))))
               (coe du_rfold_76 (coe v0) (coe v1) (coe v2)))
            (coe
               MAlonzo.Code.Algebra.Structures.du_identity'737'_752
               (MAlonzo.Code.Algebra.Bundles.d_isMonoid_938 (coe v0))
               (coe du_rfold_76 (coe v0) (coe v1) (coe v2))))
         (coe
            du_lfold'45'rfold_142 (coe v0)
            (coe MAlonzo.Code.Algebra.Bundles.d_ε_936 (coe v0)) (coe v1)
            (coe v2)))
