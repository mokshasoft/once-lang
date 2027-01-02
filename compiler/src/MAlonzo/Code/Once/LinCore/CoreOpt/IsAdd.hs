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

module MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Shape
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.CoreOpt.IsAdd._.isAddSem
d_isAddSem_12 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isAddSem_12 ~v0 = du_isAddSem_12
du_isAddSem_12 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isAddSem_12 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAddSem_1534 v2
-- Once.LinCore.CoreOpt.IsAdd.II
d_II_14 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_II_14 ~v0 = du_II_14
du_II_14 :: MAlonzo.Code.Once.Spec.Type.T_Ty_8
du_II_14
  = coe
      MAlonzo.Code.Once.Arith.Machine.IR.d_shape'45'as'45'type_50
      (coe
         MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'pair_16
         (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12)
         (coe MAlonzo.Code.Once.Arith.Machine.Shape.C_shape'45'int_12))
-- Once.LinCore.CoreOpt.IsAdd.IsAdd
d_IsAdd_20 a0 a1 a2 a3 = ()
data T_IsAdd_20 = C_add'45'01_22 | C_add'45'10_24
-- Once.LinCore.CoreOpt.IsAdd.isAdd-inv
d_isAdd'45'inv_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_IsAdd_20
d_isAdd'45'inv_32 ~v0 ~v1 ~v2 v3 ~v4 = du_isAdd'45'inv_32 v3
du_isAdd'45'inv_32 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> T_IsAdd_20
du_isAdd'45'inv_32 v0
  = case coe v0 of
      MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v1 v2 v3
        -> coe
             seq (coe v2)
             (case coe v3 of
                MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v7 v8
                  -> case coe v7 of
                       MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v10
                         -> case coe v10 of
                              MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v14
                                -> coe seq (coe v14) (coe du_inv'45'r0_58 (coe v8))
                              MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v14
                                -> coe seq (coe v14) (coe du_inv'45'r1_84 (coe v8))
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.IsAdd._.inv-r0
d_inv'45'r0_58 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_IsAdd_20
d_inv'45'r0_58 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
               ~v12 ~v13 ~v14
  = du_inv'45'r0_58 v11
du_inv'45'r0_58 ::
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 -> T_IsAdd_20
du_inv'45'r0_58 v0
  = case coe v0 of
      MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v2
        -> case coe v2 of
             MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'snd_88 v6
               -> coe seq (coe v6) (coe C_add'45'01_22)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.CoreOpt.IsAdd._.inv-r1
d_inv'45'r1_84 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Arith.Machine.Shape.T_InputShape_8 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_IsAdd_20
d_inv'45'r1_84 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
               ~v12 ~v13 ~v14
  = du_inv'45'r1_84 v11
du_inv'45'r1_84 ::
  MAlonzo.Code.Once.Arith.Machine.IR.T_MArithIR_10 -> T_IsAdd_20
du_inv'45'r1_84 v0
  = case coe v0 of
      MAlonzo.Code.Once.Arith.Machine.IR.C_ainput_20 v2
        -> case coe v2 of
             MAlonzo.Code.Once.Arith.Machine.Shape.C_go'45'fst_80 v6
               -> coe seq (coe v6) (coe C_add'45'10_24)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
