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
d_LTy_74 a0 a1 = ()
-- Once.LinCore.Code._.MV
d_MV_752 a0 a1 a2 = ()
-- Once.LinCore.Code.fsz
d_fsz_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) -> Integer
d_fsz_916 ~v0 ~v1 = du_fsz_916
du_fsz_916 :: Integer
du_fsz_916 = coe (1 :: Integer)
-- Once.LinCore.Code.Sh
d_Sh_918 a0 a1 = ()
data T_Sh_918
  = C__'8739'__928 [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
                   [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
-- Once.LinCore.Code.Sh.env
d_env_924 :: T_Sh_918 -> [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
d_env_924 v0
  = case coe v0 of
      C__'8739'__928 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Sh.ops
d_ops_926 :: T_Sh_918 -> [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
d_ops_926 v0
  = case coe v0 of
      C__'8739'__928 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Stk
d_Stk_930 a0 a1 a2 = ()
data T_Stk_930
  = C_'91''93''738'_932 |
    C__'8759''738'__938 MAlonzo.Code.Once.LinCore.Values.T_MV_954
                        T_Stk_930
-- Once.LinCore.Code.Slots
d_Slots_940 a0 a1 a2 = ()
data T_Slots_940
  = C_'91''93''7497'_942 |
    C_vw_948 MAlonzo.Code.Once.LinCore.Values.T_MV_954 T_Slots_940 |
    C_ln_956 MAlonzo.Code.Once.LinCore.Values.T_MV_954
             MAlonzo.Code.Once.LinCore.Values.T_MV_954 T_Slots_940
-- Once.LinCore.Code.see
d_see_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  [MAlonzo.Code.Once.LinCore.Core.T_LTy_178] ->
  T_Slots_940 -> MAlonzo.Code.Once.LinCore.Values.T_MV_954
d_see_962 ~v0 ~v1 ~v2 ~v3 v4 = du_see_962 v4
du_see_962 ::
  T_Slots_940 -> MAlonzo.Code.Once.LinCore.Values.T_MV_954
du_see_962 v0
  = case coe v0 of
      C_vw_948 v3 v4 -> coe v3
      C_ln_956 v4 v5 v6
        -> coe MAlonzo.Code.Once.LinCore.Values.C_mpair_962 v4 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Cfg
d_Cfg_972 a0 a1 a2 = ()
data T_Cfg_972 = C__'8741'__984 T_Slots_940 T_Stk_930
-- Once.LinCore.Code.Cfg.envs
d_envs_980 :: T_Cfg_972 -> T_Slots_940
d_envs_980 v0
  = case coe v0 of
      C__'8741'__984 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Cfg.opds
d_opds_982 :: T_Cfg_972 -> T_Stk_930
d_opds_982 v0
  = case coe v0 of
      C__'8741'__984 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.start
d_start_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) -> T_Cfg_972
d_start_986 ~v0 ~v1 = du_start_986
du_start_986 :: T_Cfg_972
du_start_986
  = coe
      C__'8741'__984
      (coe
         C_vw_948 (coe MAlonzo.Code.Once.LinCore.Values.C_mone_956)
         (coe C_'91''93''7497'_942))
      (coe
         C__'8759''738'__938
         (coe MAlonzo.Code.Once.LinCore.Values.C_mone_956)
         (coe C_'91''93''738'_932))
