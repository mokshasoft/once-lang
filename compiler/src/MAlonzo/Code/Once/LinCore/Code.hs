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
d_MV_748 a0 a1 a2 = ()
-- Once.LinCore.Code.fsz
d_fsz_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) -> Integer
d_fsz_912 ~v0 ~v1 = du_fsz_912
du_fsz_912 :: Integer
du_fsz_912 = coe (1 :: Integer)
-- Once.LinCore.Code.Sh
d_Sh_914 a0 a1 = ()
data T_Sh_914
  = C__'8739'__924 [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
                   [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
-- Once.LinCore.Code.Sh.env
d_env_920 :: T_Sh_914 -> [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
d_env_920 v0
  = case coe v0 of
      C__'8739'__924 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Sh.ops
d_ops_922 :: T_Sh_914 -> [MAlonzo.Code.Once.LinCore.Core.T_LTy_178]
d_ops_922 v0
  = case coe v0 of
      C__'8739'__924 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Stk
d_Stk_926 a0 a1 a2 = ()
data T_Stk_926
  = C_'91''93''738'_928 |
    C__'8759''738'__934 MAlonzo.Code.Once.LinCore.Values.T_MV_950
                        T_Stk_926
-- Once.LinCore.Code.Slots
d_Slots_936 a0 a1 a2 = ()
data T_Slots_936
  = C_'91''93''7497'_938 |
    C_vw_944 MAlonzo.Code.Once.LinCore.Values.T_MV_950 T_Slots_936 |
    C_ln_952 MAlonzo.Code.Once.LinCore.Values.T_MV_950
             MAlonzo.Code.Once.LinCore.Values.T_MV_950 T_Slots_936
-- Once.LinCore.Code.see
d_see_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.T_LTy_178 ->
  [MAlonzo.Code.Once.LinCore.Core.T_LTy_178] ->
  T_Slots_936 -> MAlonzo.Code.Once.LinCore.Values.T_MV_950
d_see_958 ~v0 ~v1 ~v2 ~v3 v4 = du_see_958 v4
du_see_958 ::
  T_Slots_936 -> MAlonzo.Code.Once.LinCore.Values.T_MV_950
du_see_958 v0
  = case coe v0 of
      C_vw_944 v3 v4 -> coe v3
      C_ln_952 v4 v5 v6
        -> coe MAlonzo.Code.Once.LinCore.Values.C_mpair_958 v4 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Cfg
d_Cfg_968 a0 a1 a2 = ()
data T_Cfg_968 = C__'8741'__980 T_Slots_936 T_Stk_926
-- Once.LinCore.Code.Cfg.envs
d_envs_976 :: T_Cfg_968 -> T_Slots_936
d_envs_976 v0
  = case coe v0 of
      C__'8741'__980 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.Cfg.opds
d_opds_978 :: T_Cfg_968 -> T_Stk_926
d_opds_978 v0
  = case coe v0 of
      C__'8741'__980 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Code.start
d_start_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 -> Integer) -> T_Cfg_968
d_start_982 ~v0 ~v1 = du_start_982
du_start_982 :: T_Cfg_968
du_start_982
  = coe
      C__'8741'__980
      (coe
         C_vw_944 (coe MAlonzo.Code.Once.LinCore.Values.C_mone_952)
         (coe C_'91''93''7497'_938))
      (coe
         C__'8759''738'__934
         (coe MAlonzo.Code.Once.LinCore.Values.C_mone_952)
         (coe C_'91''93''738'_928))
