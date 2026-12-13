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

module MAlonzo.Code.Once.LinCore.Image.Configurations where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.Image.Configurations._.LTy
d_LTy_78 a0 a1 = ()
-- Once.LinCore.Image.Configurations._.MV
d_MV_770 a0 a1 a2 = ()
-- Once.LinCore.Image.Configurations.fsz
d_fsz_934 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer
d_fsz_934 ~v0 ~v1 = du_fsz_934
du_fsz_934 :: Integer
du_fsz_934 = coe (1 :: Integer)
-- Once.LinCore.Image.Configurations.Sh
d_Sh_936 a0 a1 = ()
data T_Sh_936
  = C__'8739'__946 [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
                   [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
-- Once.LinCore.Image.Configurations.Sh.env
d_env_942 ::
  T_Sh_936 -> [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_942 v0
  = case coe v0 of
      C__'8739'__946 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Sh.ops
d_ops_944 ::
  T_Sh_936 -> [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_944 v0
  = case coe v0 of
      C__'8739'__946 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Stk
d_Stk_948 a0 a1 a2 = ()
data T_Stk_948
  = C_'91''93''738'_950 |
    C__'8759''738'__956 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_972
                        T_Stk_948
-- Once.LinCore.Image.Configurations.Slots
d_Slots_958 a0 a1 a2 = ()
data T_Slots_958
  = C_'91''93''7497'_960 |
    C_vw_966 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_972
             T_Slots_958 |
    C_ln_974 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_972
             MAlonzo.Code.Once.LinCore.Core.Values.T_MV_972 T_Slots_958
-- Once.LinCore.Image.Configurations.see
d_see_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Slots_958 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_972
d_see_980 ~v0 ~v1 ~v2 ~v3 v4 = du_see_980 v4
du_see_980 ::
  T_Slots_958 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_972
du_see_980 v0
  = case coe v0 of
      C_vw_966 v3 v4 -> coe v3
      C_ln_974 v4 v5 v6
        -> coe MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_980 v4 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.tailˢ
d_tail'738'_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  T_Slots_958 -> T_Slots_958
d_tail'738'_992 ~v0 ~v1 ~v2 ~v3 v4 = du_tail'738'_992 v4
du_tail'738'_992 :: T_Slots_958 -> T_Slots_958
du_tail'738'_992 v0
  = case coe v0 of
      C_vw_966 v3 v4 -> coe v4
      C_ln_974 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.seeAt
d_seeAt_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_Slots_958 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_972
d_seeAt_1002 ~v0 ~v1 ~v2 v3 v4 v5 = du_seeAt_1002 v3 v4 v5
du_seeAt_1002 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  T_Slots_958 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_972
du_seeAt_1002 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v5
        -> coe du_see_980 (coe v2)
      MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v5
        -> case coe v0 of
             (:) v6 v7
               -> coe
                    du_seeAt_1002 (coe v7) (coe v5) (coe du_tail'738'_992 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Cfg
d_Cfg_1012 a0 a1 a2 = ()
data T_Cfg_1012 = C__'8741'__1024 T_Slots_958 T_Stk_948
-- Once.LinCore.Image.Configurations.Cfg.envs
d_envs_1020 :: T_Cfg_1012 -> T_Slots_958
d_envs_1020 v0
  = case coe v0 of
      C__'8741'__1024 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.Cfg.opds
d_opds_1022 :: T_Cfg_1012 -> T_Stk_948
d_opds_1022 v0
  = case coe v0 of
      C__'8741'__1024 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.Configurations.start
d_start_1026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Cfg_1012
d_start_1026 ~v0 ~v1 = du_start_1026
du_start_1026 :: T_Cfg_1012
du_start_1026
  = coe
      C__'8741'__1024
      (coe
         C_vw_966 (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_974)
         (coe C_'91''93''7497'_960))
      (coe
         C__'8759''738'__956
         (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mone_974)
         (coe C_'91''93''738'_950))
