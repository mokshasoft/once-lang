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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.OrderedFold where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Primitive
import qualified MAlonzo.Code.Algebra.Bundles
import qualified MAlonzo.Code.Algebra.Consequences.Base
import qualified MAlonzo.Code.Algebra.Structures
import qualified MAlonzo.Code.Function.Base
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold
import qualified MAlonzo.Code.Relation.Binary.Reasoning.Base.Single
import qualified MAlonzo.Code.Relation.Binary.Reasoning.Syntax
import qualified MAlonzo.Code.Relation.Binary.Structures

-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.F.lfold
d_lfold_92 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
d_lfold_92 ~v0 ~v1 v2 = du_lfold_92 v2
du_lfold_92 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
du_lfold_92 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_lfold_86
      (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.F.reassoc
d_reassoc_94 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
d_reassoc_94 ~v0 ~v1 v2 = du_reassoc_94 v2
du_reassoc_94 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
du_reassoc_94 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_reassoc_160
      (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.F.rfold
d_rfold_96 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
d_rfold_96 ~v0 ~v1 v2 = du_rfold_96 v2
du_rfold_96 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  AgdaAny -> [AgdaAny] -> AgdaAny
du_rfold_96 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_rfold_76
      (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.addO
d_addO_138 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> AgdaAny -> AgdaAny
d_addO_138 ~v0 ~v1 v2 v3 v4 v5 = du_addO_138 v2 v3 v4 v5
du_addO_138 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_addO_138 v0 v1 v2 v3
  = if coe v1
      then coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v2 v3
      else coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v3 v2
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.addO-∙
d_addO'45''8729'_154 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> AgdaAny -> AgdaAny
d_addO'45''8729'_154 ~v0 ~v1 v2 v3 v4 v5
  = du_addO'45''8729'_154 v2 v3 v4 v5
du_addO'45''8729'_154 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_addO'45''8729'_154 v0 v1 v2 v3
  = if coe v1
      then coe
             MAlonzo.Code.Relation.Binary.Structures.d_refl_36
             (MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                (coe
                   MAlonzo.Code.Algebra.Structures.d_isMagma_496
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                      (coe
                         MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                         (coe
                            MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                            (coe v0))))))
             (coe du_addO_138 (coe v0) (coe v1) (coe v2) (coe v3))
      else coe
             MAlonzo.Code.Algebra.Structures.d_comm_776
             (MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020 (coe v0))
             v3 v2
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.lfold
d_lfold_164 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> [AgdaAny] -> AgdaAny
d_lfold_164 ~v0 ~v1 v2 v3 v4 v5 = du_lfold_164 v2 v3 v4 v5
du_lfold_164 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> [AgdaAny] -> AgdaAny
du_lfold_164 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v2
      (:) v4 v5
        -> coe
             du_lfold_164 (coe v0) (coe v1)
             (coe du_addO_138 (coe v0) (coe v1) (coe v4) (coe v2)) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.rfold
d_rfold_178 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> [AgdaAny] -> AgdaAny
d_rfold_178 ~v0 ~v1 v2 v3 v4 v5 = du_rfold_178 v2 v3 v4 v5
du_rfold_178 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> [AgdaAny] -> AgdaAny
du_rfold_178 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v2
      (:) v4 v5
        -> coe
             du_addO_138 (coe v0) (coe v1) (coe v4)
             (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.lfold-F
d_lfold'45'F_200 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> AgdaAny -> [AgdaAny] -> AgdaAny -> AgdaAny
d_lfold'45'F_200 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_lfold'45'F_200 v2 v3 v4 v5 v6 v7
du_lfold'45'F_200 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> AgdaAny -> [AgdaAny] -> AgdaAny -> AgdaAny
du_lfold'45'F_200 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             du_lfold'45'F_200 (coe v0) (coe v1)
             (coe du_addO_138 (coe v0) (coe v1) (coe v6) (coe v2))
             (coe
                MAlonzo.Code.Function.Base.du_'8739'_'10217''45'__298
                (\ v8 v9 -> v9)
                (\ v8 -> coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v8 v6)
                v2 v3)
             (coe v7)
             (coe
                MAlonzo.Code.Relation.Binary.Structures.d_trans_40
                (MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_isMagma_496
                      (coe
                         MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                         (coe
                            MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                            (coe
                               MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                               (coe v0))))))
                (coe du_addO_138 (coe v0) (coe v1) (coe v6) (coe v2))
                (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v6 v2)
                (coe
                   MAlonzo.Code.Function.Base.du_'8739'_'10217''45'__298
                   (\ v8 v9 -> v9)
                   (\ v8 -> coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v8 v6)
                   v2 v3)
                (coe du_addO'45''8729'_154 (coe v0) (coe v1) (coe v6) (coe v2))
                (coe
                   MAlonzo.Code.Relation.Binary.Structures.d_trans_40
                   (MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                      (coe
                         MAlonzo.Code.Algebra.Structures.d_isMagma_496
                         (coe
                            MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                            (coe
                               MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                               (coe
                                  MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                  (coe v0))))))
                   (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v6 v2)
                   (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v2 v6)
                   (coe
                      MAlonzo.Code.Function.Base.du_'8739'_'10217''45'__298
                      (\ v8 v9 -> v9)
                      (\ v8 -> coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v8 v6)
                      v2 v3)
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_comm_776
                      (MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020 (coe v0))
                      v6 v2)
                   (coe
                      MAlonzo.Code.Algebra.Consequences.Base.du_'8729''45'cong'691'_46
                      (MAlonzo.Code.Algebra.Structures.d_'8729''45'cong_188
                         (coe
                            MAlonzo.Code.Algebra.Structures.d_isMagma_496
                            (coe
                               MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                               (coe
                                  MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                  (coe
                                     MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                     (coe v0))))))
                      (MAlonzo.Code.Relation.Binary.Structures.d_refl_36
                         (coe
                            MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                            (coe
                               MAlonzo.Code.Algebra.Structures.d_isMagma_496
                               (coe
                                  MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                                  (coe
                                     MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                     (coe
                                        MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                        (coe v0)))))))
                      v6 v2 v3 v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.rfold-F
d_rfold'45'F_224 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> [AgdaAny] -> AgdaAny
d_rfold'45'F_224 ~v0 ~v1 v2 v3 v4 v5
  = du_rfold'45'F_224 v2 v3 v4 v5
du_rfold'45'F_224 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> [AgdaAny] -> AgdaAny
du_rfold'45'F_224 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Relation.Binary.Structures.d_refl_36
             (MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                (coe
                   MAlonzo.Code.Algebra.Structures.d_isMagma_496
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                      (coe
                         MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                         (coe
                            MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                            (coe v0))))))
             (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3))
      (:) v4 v5
        -> coe
             MAlonzo.Code.Relation.Binary.Structures.d_trans_40
             (MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                (coe
                   MAlonzo.Code.Algebra.Structures.d_isMagma_496
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                      (coe
                         MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                         (coe
                            MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                            (coe v0))))))
             (coe
                du_addO_138 (coe v0) (coe v1) (coe v4)
                (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v5)))
             (coe
                MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v4
                (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v5)))
             (coe
                MAlonzo.Code.Function.Base.du_'8739'_'10217''45'__298
                (\ v6 v7 -> v7)
                (coe MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v4)
                (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_rfold_76
                   (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0)) (coe v2)
                   (coe v5)))
             (coe
                du_addO'45''8729'_154 (coe v0) (coe v1) (coe v4)
                (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v5)))
             (coe
                MAlonzo.Code.Algebra.Consequences.Base.du_'8729''45'cong'737'_42
                (MAlonzo.Code.Algebra.Structures.d_'8729''45'cong_188
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_isMagma_496
                      (coe
                         MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                         (coe
                            MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                            (coe
                               MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                               (coe v0))))))
                (MAlonzo.Code.Relation.Binary.Structures.d_refl_36
                   (coe
                      MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                      (coe
                         MAlonzo.Code.Algebra.Structures.d_isMagma_496
                         (coe
                            MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                            (coe
                               MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                               (coe
                                  MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                  (coe v0)))))))
                v4 (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v5))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_rfold_76
                   (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0)) (coe v2)
                   (coe v5))
                (coe du_rfold'45'F_224 (coe v0) (coe v1) (coe v2) (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.reassoc
d_reassoc_244 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> [AgdaAny] -> AgdaAny
d_reassoc_244 ~v0 ~v1 v2 v3 v4 v5 = du_reassoc_244 v2 v3 v4 v5
du_reassoc_244 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> AgdaAny -> [AgdaAny] -> AgdaAny
du_reassoc_244 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_begin__46
      (\ v4 v5 v6 ->
         coe
           MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_start_36 v6)
      (coe
         du_addO_138 (coe v0) (coe v1) (coe v2)
         (coe
            du_lfold_164 (coe v0) (coe v1)
            (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3)))
      (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3))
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
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                           (coe
                              MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                              (coe v0))))))))
         (coe
            du_addO_138 (coe v0) (coe v1) (coe v2)
            (coe
               du_lfold_164 (coe v0) (coe v1)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3)))
         (coe
            MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v2
            (coe
               du_lfold_164 (coe v0) (coe v1)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3)))
         (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3))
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
                           (coe
                              MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                              (coe
                                 MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                 (coe v0))))))))
            (coe
               MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v2
               (coe
                  du_lfold_164 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3)))
            (coe
               MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v2
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_lfold_86
                  (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3)))
            (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3))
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
                              (coe
                                 MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                 (coe
                                    MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                    (coe v0))))))))
               (coe
                  MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0 v2
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_lfold_86
                     (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
                     (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3)))
               (coe
                  MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_lfold_86
                     (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
                     (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3))
                  v2)
               (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3))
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
                                 (coe
                                    MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                    (coe
                                       MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                       (coe v0))))))))
                  (coe
                     MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_lfold_86
                        (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
                        (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3))
                     v2)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_rfold_76
                     (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0)) (coe v2)
                     (coe v3))
                  (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3))
                  (coe
                     MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8776''45''10216'_372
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
                                    (coe
                                       MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                       (coe
                                          MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                          (coe v0))))))))
                     (MAlonzo.Code.Relation.Binary.Structures.d_sym_38
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                           (coe
                              MAlonzo.Code.Algebra.Structures.d_isMagma_496
                              (coe
                                 MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                                 (coe
                                    MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                    (coe
                                       MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                       (coe v0)))))))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_rfold_76
                        (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0)) (coe v2)
                        (coe v3))
                     (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3))
                     (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3))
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
                                       (coe
                                          MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                          (coe
                                             MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                             (coe v0))))))))
                        (coe du_rfold_178 (coe v0) (coe v1) (coe v2) (coe v3)))
                     (coe du_rfold'45'F_224 (coe v0) (coe v1) (coe v2) (coe v3)))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_reassoc_160
                     (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0)) (coe v2)
                     (coe v3)))
               (coe
                  MAlonzo.Code.Algebra.Structures.d_comm_776
                  (MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020 (coe v0))
                  v2
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_lfold_86
                     (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
                     (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3))))
            (coe
               MAlonzo.Code.Algebra.Consequences.Base.du_'8729''45'cong'737'_42
               (MAlonzo.Code.Algebra.Structures.d_'8729''45'cong_188
                  (coe
                     MAlonzo.Code.Algebra.Structures.d_isMagma_496
                     (coe
                        MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                           (coe
                              MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                              (coe v0))))))
               (MAlonzo.Code.Relation.Binary.Structures.d_refl_36
                  (coe
                     MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                     (coe
                        MAlonzo.Code.Algebra.Structures.d_isMagma_496
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                           (coe
                              MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                              (coe
                                 MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                 (coe v0)))))))
               v2
               (coe
                  du_lfold_164 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ForwardFold.du_lfold_86
                  (coe MAlonzo.Code.Algebra.Bundles.du_monoid_1066 (coe v0))
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3))
               (coe
                  du_lfold'45'F_200 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0))
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3)
                  (coe
                     MAlonzo.Code.Relation.Binary.Structures.d_refl_36
                     (MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isMagma_496
                           (coe
                              MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                              (coe
                                 MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                 (coe
                                    MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                    (coe v0))))))
                     (MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0))))))
         (coe
            du_addO'45''8729'_154 (coe v0) (coe v1) (coe v2)
            (coe
               du_lfold_164 (coe v0) (coe v1)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v3))))
-- Once.LinCore.VCode.Arm.Monoid.OrderedFold.reassoc-unit
d_reassoc'45'unit_256 ::
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Agda.Primitive.T_Level_18 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> [AgdaAny] -> AgdaAny
d_reassoc'45'unit_256 ~v0 ~v1 v2 v3 v4
  = du_reassoc'45'unit_256 v2 v3 v4
du_reassoc'45'unit_256 ::
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996 ->
  Bool -> [AgdaAny] -> AgdaAny
du_reassoc'45'unit_256 v0 v1 v2
  = coe
      MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_begin__46
      (\ v3 v4 v5 ->
         coe
           MAlonzo.Code.Relation.Binary.Reasoning.Base.Single.du_start_36 v5)
      (coe
         du_lfold_164 (coe v0) (coe v1)
         (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))
      (coe
         du_rfold_178 (coe v0) (coe v1)
         (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))
      (coe
         MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8776''45''10216'_372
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
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                           (coe
                              MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                              (coe v0))))))))
         (MAlonzo.Code.Relation.Binary.Structures.d_sym_38
            (coe
               MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
               (coe
                  MAlonzo.Code.Algebra.Structures.d_isMagma_496
                  (coe
                     MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                     (coe
                        MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                        (coe
                           MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                           (coe v0)))))))
         (coe
            du_lfold_164 (coe v0) (coe v1)
            (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))
         (coe
            MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0
            (MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0))
            (coe
               du_lfold_164 (coe v0) (coe v1)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2)))
         (coe
            du_rfold_178 (coe v0) (coe v1)
            (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))
         (coe
            MAlonzo.Code.Relation.Binary.Reasoning.Syntax.du_step'45''8776''45''10216'_372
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
                           (coe
                              MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                              (coe
                                 MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                 (coe v0))))))))
            (MAlonzo.Code.Relation.Binary.Structures.d_sym_38
               (coe
                  MAlonzo.Code.Algebra.Structures.d_isEquivalence_186
                  (coe
                     MAlonzo.Code.Algebra.Structures.d_isMagma_496
                     (coe
                        MAlonzo.Code.Algebra.Structures.d_isSemigroup_722
                        (coe
                           MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                           (coe
                              MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                              (coe v0)))))))
            (coe
               MAlonzo.Code.Algebra.Bundles.d__'8729'__1016 v0
               (MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0))
               (coe
                  du_lfold_164 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2)))
            (coe
               du_addO_138 (coe v0) (coe v1)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0))
               (coe
                  du_lfold_164 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2)))
            (coe
               du_rfold_178 (coe v0) (coe v1)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))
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
                              (coe
                                 MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                 (coe
                                    MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                    (coe v0))))))))
               (coe
                  du_addO_138 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0))
                  (coe
                     du_lfold_164 (coe v0) (coe v1)
                     (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2)))
               (coe
                  du_rfold_178 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))
               (coe
                  du_rfold_178 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))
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
                                 (coe
                                    MAlonzo.Code.Algebra.Structures.d_isMonoid_774
                                    (coe
                                       MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020
                                       (coe v0))))))))
                  (coe
                     du_rfold_178 (coe v0) (coe v1)
                     (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2)))
               (coe
                  du_reassoc_244 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2)))
            (coe
               du_addO'45''8729'_154 (coe v0) (coe v1)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0))
               (coe
                  du_lfold_164 (coe v0) (coe v1)
                  (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))))
         (coe
            MAlonzo.Code.Algebra.Structures.du_identity'737'_752
            (MAlonzo.Code.Algebra.Structures.d_isMonoid_774
               (coe
                  MAlonzo.Code.Algebra.Bundles.d_isCommutativeMonoid_1020 (coe v0)))
            (coe
               du_lfold_164 (coe v0) (coe v1)
               (coe MAlonzo.Code.Algebra.Bundles.d_ε_1018 (coe v0)) (coe v2))))
