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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.WordOp where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Algebra.Bundles
import qualified MAlonzo.Code.Algebra.Structures
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.OrderedFold
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Relation.Binary.Structures

-- Once.LinCore.VCode.Arm.Monoid.WordOp._._⊕_
d__'8853'__16 :: Integer -> Integer -> Integer -> Integer
d__'8853'__16 v0
  = coe MAlonzo.Code.Once.Spec.Word.d__'8853'__28 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.WordOp._.Word
d_Word_18 :: Integer -> ()
d_Word_18 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp._.fromℤ
d_fromℤ_20 :: Integer -> Integer -> Integer
d_fromℤ_20 v0 = coe MAlonzo.Code.Once.Spec.Word.d_fromℤ_22 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.WordOp._.norm
d_norm_26 :: Integer -> Integer -> Integer
d_norm_26 v0 = coe MAlonzo.Code.Once.Spec.Word.d_norm_18 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.WordOp.norm-norm
d_norm'45'norm_30 ::
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_norm'45'norm_30 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.op
d_op_34 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Integer -> Integer -> Integer
d_op_34 v0 ~v1 = du_op_34 v0
du_op_34 :: Integer -> Integer -> Integer -> Integer
du_op_34 v0
  = coe MAlonzo.Code.Once.Spec.Word.d__'8853'__28 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.WordOp.op-normed
d_op'45'normed_42 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_op'45'normed_42 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.fromℤ-normed
d_fromℤ'45'normed_50 ::
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fromℤ'45'normed_50 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.norm-l
d_norm'45'l_60 ::
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_norm'45'l_60 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.norm-r
d_norm'45'r_72 ::
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_norm'45'r_72 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.both
d_both_82 ::
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_both_82 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.cong⊕
d_cong'8853'_96 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_cong'8853'_96 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.assoc⊕
d_assoc'8853'_120 ::
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_assoc'8853'_120 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.idˡ⊕
d_id'737''8853'_130 ::
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_id'737''8853'_130 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.comm⊕
d_comm'8853'_138 ::
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_comm'8853'_138 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.wordMonoid
d_wordMonoid_146 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996
d_wordMonoid_146 v0 ~v1 = du_wordMonoid_146 v0
du_wordMonoid_146 ::
  Integer -> MAlonzo.Code.Algebra.Bundles.T_CommutativeMonoid_996
du_wordMonoid_146 v0
  = coe
      MAlonzo.Code.Algebra.Bundles.C_constructor_1088
      (coe du_op_34 (coe v0))
      (MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
         (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.du_unitLit_14))
      (coe du_isCM_160)
-- Once.LinCore.VCode.Arm.Monoid.WordOp._.isCM
d_isCM_160 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Algebra.Structures.T_IsCommutativeMonoid_764
d_isCM_160 ~v0 ~v1 ~v2 = du_isCM_160
du_isCM_160 ::
  MAlonzo.Code.Algebra.Structures.T_IsCommutativeMonoid_764
du_isCM_160
  = coe
      MAlonzo.Code.Algebra.Structures.C_constructor_820
      (coe
         MAlonzo.Code.Algebra.Structures.C_constructor_758
         (coe
            MAlonzo.Code.Algebra.Structures.C_constructor_522
            (coe
               MAlonzo.Code.Algebra.Structures.C_constructor_210
               (coe
                  MAlonzo.Code.Relation.Binary.Structures.C_constructor_46 erased
                  erased erased)
               erased)
            erased)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
      erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.Folds._.addO
d_addO_174 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Bool -> Integer -> Integer -> Integer
d_addO_174 v0 ~v1 = du_addO_174 v0
du_addO_174 :: Integer -> Bool -> Integer -> Integer -> Integer
du_addO_174 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.OrderedFold.du_addO_140
      (coe du_wordMonoid_146 (coe v0))
-- Once.LinCore.VCode.Arm.Monoid.WordOp.Folds._.lfold
d_lfold_176 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Bool -> Integer -> [Integer] -> Integer
d_lfold_176 v0 ~v1 = du_lfold_176 v0
du_lfold_176 :: Integer -> Bool -> Integer -> [Integer] -> Integer
du_lfold_176 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.OrderedFold.du_lfold_166
      (coe du_wordMonoid_146 (coe v0))
-- Once.LinCore.VCode.Arm.Monoid.WordOp.Folds._.rfold
d_rfold_178 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Bool -> Integer -> [Integer] -> Integer
d_rfold_178 v0 ~v1 = du_rfold_178 v0
du_rfold_178 :: Integer -> Bool -> Integer -> [Integer] -> Integer
du_rfold_178 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.OrderedFold.du_rfold_180
      (coe du_wordMonoid_146 (coe v0))
-- Once.LinCore.VCode.Arm.Monoid.WordOp.Folds.addO-normed
d_addO'45'normed_186 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Bool ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_addO'45'normed_186 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.Folds.lfold-normed
d_lfold'45'normed_202 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Bool ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lfold'45'normed_202 = erased
-- Once.LinCore.VCode.Arm.Monoid.WordOp.Folds.rfold-normed
d_rfold'45'normed_226 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Bool ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rfold'45'normed_226 = erased
