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

module MAlonzo.Code.Once.LinCore.Compile.Loader where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Type

-- Once.LinCore.Compile.Loader.bw
d_bw_8 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer
d_bw_8 v0 = coe seq (coe v0) (coe (1 :: Integer))
-- Once.LinCore.Compile.Loader.ldConst
d_ldConst_12 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3414
d_ldConst_12 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3416
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3410
                (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3416
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3410
                (coe MAlonzo.Code.Once.Spec.Type.C_Float_34)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
