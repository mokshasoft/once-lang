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

module MAlonzo.Code.Once.LinCore.Compile.RegisterOpsAt where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.LinCore.Compile.RegisterOpsAt.isPool
d_isPool_8 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 -> Bool
d_isPool_8 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_96
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_98
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.RegisterOpsAt.opsAt
d_opsAt_10 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.T_Alloc_94 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930
d_opsAt_10 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_constructor_992
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_inline_966 (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_inlineL_972 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_mem'45'opnd_974 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_imm'45'opnd_976 (coe v2))
      (coe v0) (coe d_isPool_8 (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_align'45'1_982 (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_sig'45'clob_984 (coe v2))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rkill_990 (coe v2))
