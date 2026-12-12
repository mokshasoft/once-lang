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

module MAlonzo.Code.Once.LinCore.CoreOpt.Pipeline where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.LentPass
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Lifted
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Pipeline._.LTy
d_LTy_1 a0 = ()
-- Once.LinCore.CoreOpt.Pipeline._.Defs
d_Defs_14 a0 a1 = ()
-- Once.LinCore.CoreOpt.Pipeline._.LTm
d_LTm_16 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_16 = erased
-- Once.LinCore.CoreOpt.Pipeline.coreDefs
d_coreDefs_46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556
d_coreDefs_46 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.LentPass.d_lentDefs_1596 (coe v0)
      (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.d_optDefs_1460 (coe v0)
         (coe v1) (coe v2))
-- Once.LinCore.CoreOpt.Pipeline.coreTm
d_coreTm_52 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2556 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_coreTm_52 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.LentPass.d_lentTm_1488 (coe v0)
      (coe v1) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.LentPass.d_lentDefs_1596 (coe v0)
         (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.d_optDefs_1460 (coe v0)
            (coe v1) (coe v2)))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Lifted.d_opt_1284 (coe v0)
         (coe v1) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
