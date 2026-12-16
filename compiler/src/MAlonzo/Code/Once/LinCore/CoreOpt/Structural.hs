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

module MAlonzo.Code.Once.LinCore.CoreOpt.Structural where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.CoreOpt.Structural._.Cx
d_Cx_42 a0 = ()
-- Once.LinCore.CoreOpt.Structural._.LTy
d_LTy_76 a0 = ()
-- Once.LinCore.CoreOpt.Structural._.Tm
d_Tm_106 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.CoreOpt.Structural.Smc
d_Smc_788 a0 a1 a2 a3 a4 a5 = ()
data T_Smc_788
  = C_s'45'id_796 | C_s'45''8728'_810 T_Smc_788 T_Smc_788 |
    C_s'45''8855'_826 T_Smc_788 T_Smc_788 | C_s'45'a_836 |
    C_s'45'a'8315'_846 | C_s'45'sw_854 | C_s'45'ρ_860 |
    C_s'45'ρ'8315'_866 | C_s'45'λ_872 | C_s'45'λ'8315'_878 |
    C_s'45'b_888 T_Smc_788
-- Once.LinCore.CoreOpt.Structural.smc?
d_smc'63'_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Smc_788
d_smc'63'_900 ~v0 ~v1 ~v2 v3 v4 v5 = du_smc'63'_900 v3 v4 v5
du_smc'63'_900 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Smc_788
du_smc'63'_900 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_s'45'id_796)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v5 v8 v9
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780
                (coe C_s'45''8728'_810)
                (coe du_smc'63'_900 (coe v5) (coe v1) (coe v8))
                (coe du_smc'63'_900 (coe v0) (coe v5) (coe v9))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v9 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                         -> coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780
                              (coe C_s'45''8855'_826)
                              (coe du_smc'63'_900 (coe v11) (coe v13) (coe v9))
                              (coe du_smc'63'_900 (coe v12) (coe v14) (coe v10))
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_s'45'ρ_860)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_s'45'ρ'8315'_866)
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_s'45'λ_872)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_s'45'λ'8315'_878)
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                                       -> coe
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                            (coe C_s'45'a_836)
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v9 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                         -> case coe v1 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                                -> case coe v12 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                                       -> coe
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                            (coe C_s'45'a'8315'_846)
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
                  -> case coe v1 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_s'45'sw_854)
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v7
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
                (coe C_s'45'b_888) (coe du_smc'63'_900 (coe v0) (coe v1) (coe v7))
         _ -> coe v3)
-- Once.LinCore.CoreOpt.Structural.Pure
d_Pure_922 a0 a1 a2 a3 a4 a5 = ()
data T_Pure_922
  = C_p'45'smc_934 T_Smc_788 |
    C_p'45''8728'_948 T_Pure_922 T_Pure_922 |
    C_p'45''8855'_964 T_Pure_922 T_Pure_922 | C_p'45'drop_970 |
    C_p'45'inl_978 | C_p'45'inr_986 | C_p'45'con_994 |
    C_p'45'b_1004 T_Pure_922 | C_p'45'fst_1016 T_Pure_922 |
    C_p'45'snd_1028 T_Pure_922
-- Once.LinCore.CoreOpt.Structural.pure?
d_pure'63'_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pure_922
d_pure'63'_1040 ~v0 ~v1 v2 v3 v4 v5 = du_pure'63'_1040 v2 v3 v4 v5
du_pure'63'_1040 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Maybe T_Pure_922
du_pure'63'_1040 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_p'45'smc_934 (coe C_s'45'id_796))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780
                (coe C_p'45''8728'_948)
                (coe du_pure'63'_1040 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_pure'63'_1040 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780
                              (coe C_p'45''8855'_964)
                              (coe du_pure'63'_1040 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_pure'63'_1040 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_p'45'smc_934 (coe C_s'45'ρ_860))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_p'45'smc_934 (coe C_s'45'ρ'8315'_866))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_p'45'smc_934 (coe C_s'45'λ_872))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe C_p'45'smc_934 (coe C_s'45'λ'8315'_878))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> case coe v9 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                                -> case coe v14 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                       -> coe
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                            (coe C_p'45'smc_934 (coe C_s'45'a_836))
                                     _ -> coe v4
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v9 v10
                  -> case coe v10 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v11 v12
                         -> case coe v2 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v13 v14
                                -> case coe v13 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                       -> coe
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                            (coe C_p'45'smc_934 (coe C_s'45'a'8315'_846))
                                     _ -> coe v4
                              _ -> coe v4
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe C_p'45'smc_934 (coe C_s'45'sw_854))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_p'45'drop_970)
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_p'45'inl_978)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_p'45'inr_986)
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
                (coe C_p'45'b_1004)
                (coe
                   du_pure'63'_1040
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1)
                   (coe v2) (coe v8))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
                       (coe C_p'45'fst_1016)
                       (coe du_pure'63'_1040 (coe v10) (coe v1) (coe v2) (coe v9))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
                       (coe C_p'45'snd_1028)
                       (coe du_pure'63'_1040 (coe v11) (coe v1) (coe v2) (coe v9))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v7
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v8
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_p'45'con_994)
                _ -> coe v4
         _ -> coe v4)
-- Once.LinCore.CoreOpt.Structural.Still
d_Still_1068 a0 a1 a2 a3 a4 a5 = ()
data T_Still_1068
  = C_t'45'pure_1080 T_Pure_922 | C_t'45'copy_1084 |
    C_t'45''8728'_1098 T_Still_1068 T_Still_1068 |
    C_t'45''8855'_1114 T_Still_1068 T_Still_1068 |
    C_t'45'b_1124 T_Still_1068 | C_t'45'fst_1136 T_Still_1068 |
    C_t'45'snd_1148 T_Still_1068
-- Once.LinCore.CoreOpt.Structural.still?
d_still'63'_1160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Still_1068
d_still'63'_1160 ~v0 ~v1 v2 v3 v4 v5
  = du_still'63'_1160 v2 v3 v4 v5
du_still'63'_1160 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe T_Still_1068
du_still'63'_1160 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
              (coe C_t'45'pure_1080)
              (coe du_pure'63'_1040 (coe v0) (coe v1) (coe v2) (coe v3)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v6 v9 v10
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780
                (coe C_t'45''8728'_1098)
                (coe du_still'63'_1160 (coe v0) (coe v6) (coe v2) (coe v9))
                (coe du_still'63'_1160 (coe v0) (coe v1) (coe v6) (coe v10))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v10 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v12 v13
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
                         -> coe
                              MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m2_780
                              (coe C_t'45''8855'_1114)
                              (coe du_still'63'_1160 (coe v0) (coe v12) (coe v14) (coe v10))
                              (coe du_still'63'_1160 (coe v0) (coe v13) (coe v15) (coe v11))
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v8
           -> coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
                (coe C_t'45'b_1124)
                (coe
                   du_still'63'_1160
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1)
                   (coe v2) (coe v8))
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
                       (coe C_t'45'fst_1136)
                       (coe du_still'63'_1160 (coe v10) (coe v1) (coe v2) (coe v9))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v10 v11
                  -> coe
                       MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_m1_798
                       (coe C_t'45'snd_1148)
                       (coe du_still'63'_1160 (coe v11) (coe v1) (coe v2) (coe v9))
                _ -> coe v4
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_t'45'copy_1084)
         _ -> coe v4)
