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

module MAlonzo.Code.Once.LinCore.Code where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.LinCore.Values
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Code._.LTy
d_LTy_76 a0 a1 = ()
-- Once.LinCore.Code._.MV
d_MV_774 a0 a1 a2 = ()
-- Once.LinCore.Code.fsz
d_fsz_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) -> Integer
d_fsz_938 ~v0 ~v1 = du_fsz_938
du_fsz_938 :: Integer
du_fsz_938 = coe (1 :: Integer)
-- Once.LinCore.Code.Sh
d_Sh_940 a0 a1 = ()
data T_Sh_940
  = C__'8739'__950 [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
                   [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
-- Once.LinCore.Code.Sh.env
d_env_946 :: T_Sh_940 -> [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
d_env_946 v0
  = case coe v0 of
      C__'8739'__950 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Sh.ops
d_ops_948 :: T_Sh_940 -> [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
d_ops_948 v0
  = case coe v0 of
      C__'8739'__950 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Stk
d_Stk_952 a0 a1 a2 = ()
data T_Stk_952
  = C_'91''93''738'_954 |
    C__'8759''738'__960 MAlonzo.Code.Once.LinCore.Values.T_MV_976
                        T_Stk_952
-- Once.LinCore.Code.Slots
d_Slots_962 a0 a1 a2 = ()
data T_Slots_962
  = C_'91''93''7497'_964 |
    C_vw_970 MAlonzo.Code.Once.LinCore.Values.T_MV_976 T_Slots_962 |
    C_ln_978 MAlonzo.Code.Once.LinCore.Values.T_MV_976
             MAlonzo.Code.Once.LinCore.Values.T_MV_976 T_Slots_962
-- Once.LinCore.Code.see
d_see_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  [MAlonzo.Code.Once.LinCore.Core.T_LTy_178] ->
  T_Slots_962 -> MAlonzo.Code.Once.LinCore.Values.T_MV_976
d_see_984 ~v0 ~v1 ~v2 ~v3 v4 = du_see_984 v4
du_see_984 ::
  T_Slots_962 -> MAlonzo.Code.Once.LinCore.Values.T_MV_976
du_see_984 v0
  = case coe v0 of
      C_vw_970 v3 v4 -> coe v3
      C_ln_978 v4 v5 v6
        -> coe MAlonzo.Code.Once.LinCore.Values.C_mpair_984 v4 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Cfg
d_Cfg_994 a0 a1 a2 = ()
data T_Cfg_994 = C__'8741'__1006 T_Slots_962 T_Stk_952
-- Once.LinCore.Code.Cfg.envs
d_envs_1002 :: T_Cfg_994 -> T_Slots_962
d_envs_1002 v0
  = case coe v0 of
      C__'8741'__1006 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Cfg.opds
d_opds_1004 :: T_Cfg_994 -> T_Stk_952
d_opds_1004 v0
  = case coe v0 of
      C__'8741'__1006 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.start
d_start_1008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) -> T_Cfg_994
d_start_1008 ~v0 ~v1 = du_start_1008
du_start_1008 :: T_Cfg_994
du_start_1008
  = coe
      C__'8741'__1006
      (coe
         C_vw_970 (coe MAlonzo.Code.Once.LinCore.Values.C_mone_978)
         (coe C_'91''93''7497'_964))
      (coe
         C__'8759''738'__960
         (coe MAlonzo.Code.Once.LinCore.Values.C_mone_978)
         (coe C_'91''93''738'_954))
